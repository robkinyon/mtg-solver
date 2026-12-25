#!/usr/bin/env python3
"""Compare experimental match estimators against the exact E2E fixtures offline."""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path
import subprocess
import sys
import time

from resource_limits import positive_count, memory_bytes

ROOT = Path(__file__).resolve().parent


def percentages(value):
    numbers = [positive_count(x) for x in value.split(',')]
    if any(x > 100 for x in numbers):
        raise argparse.ArgumentTypeError('percentages must be 1–100')
    return numbers


def sample_sizes(value):
    return [positive_count(x) for x in value.split(',')]


def win_rates(result):
    total = int(result['deals_per_seating'])
    rates = []
    for seat in ('a_on_play', 'b_on_play'):
        a, b = (int(result[seat][key]) for key in ('a_wins', 'b_wins'))
        if a + b != total or total <= 0:
            raise ValueError('invalid win counts')
        rates.append(Fraction(a, total))
    return rates


def wilson(p, n):
    # 97.5% per seating gives at least 95% simultaneous coverage (Bonferroni).
    z = 2.2414027276
    p = float(p)
    denominator = 1 + z*z/n
    center = (p + z*z/(2*n))/denominator
    radius = z*math.sqrt(p*(1-p)/n + z*z/(4*n*n))/denominator
    return max(0, center-radius), min(1, center+radius)


def favored(p):
    return 'A' if p > Fraction(1, 2) else 'B' if p < Fraction(1, 2) else 'tie'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fixtures', type=Path, action='append', help='match E2E fixture JSON (repeatable)')
    parser.add_argument('--case', action='append', help='fixture name (repeatable)')
    parser.add_argument('--coverage', type=percentages, default=[50, 64, 80, 90, 95, 100])
    parser.add_argument('--pair-percent', type=percentages, default=[20])
    parser.add_argument('--samples', type=sample_sizes, default=[1000, 10000])
    parser.add_argument('--repetitions', type=positive_count, default=3)
    parser.add_argument('--seed', type=int, default=1)
    parser.add_argument('--lookahead', type=int, choices=range(3))
    parser.add_argument('--methods', nargs='+', choices=['joint', 'independent', 'pairs', 'sample'], default=['joint', 'independent', 'pairs', 'sample'])
    parser.add_argument('--timeout', type=positive_count, default=600)
    parser.add_argument('--num-cpus', type=positive_count)
    parser.add_argument('--max-ram', type=memory_bytes)
    parser.add_argument('--output', type=Path, default=Path('approximation-results'))
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    paths = args.fixtures or [ROOT/'tests/fixtures/match.json']
    cases = {case['name']: case['args'][1:] for path in paths for case in json.loads(path.read_text()) if case['args'][0]=='match'}
    if args.list:
        print('\n'.join(cases))
        return
    names = args.case or (list(cases) if args.fixtures else ['pups_4_8_vs_5_7', 'bolt_vs_pup_lookahead_0', 'growth_vs_bolt'])
    if not set(names) <= cases.keys():
        parser.error('unknown fixture; use --list')
    args.output.mkdir(parents=True, exist_ok=True)
    subprocess.run([str(ROOT/'run.sh'), '--target', 'go', 'build'], check=True)
    binary = ROOT/'build/dafny-cli-go'
    # The wrapper limits memory, so an oversized case fails alone instead of ending the whole run.
    launcher = [sys.executable, str(ROOT/'resource_limits.py'), str(binary)]
    if args.max_ram:
        launcher += ['--max-ram', f'{args.max_ram}B']
    if args.num_cpus:
        launcher += ['--num-cpus', str(args.num_cpus)]
    report = ['# Match approximation experiments', '', 'All rates and errors are percentage points. Speedup is exact elapsed / experimental elapsed. Deterministic intervals bound the exact result. Sample intervals are approximate 95% confidence intervals.', '', '| Case | Method | Value | Seed | Coverage | Pairs | Exact A | Est. A | Signed error | Favored exact/est. | Interval A | Seconds | Speedup |', '|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|---:|---:|']
    with (args.output/'results.jsonl').open('w') as log:
        def record(row):
            log.write(json.dumps(row)+'\n')
            log.flush()
        def run(case, method, parameters, options):
            print(f'{case}: {method} {parameters}', flush=True)
            command = launcher + (['match', '--json'] if method=='exact' else ['experiment-match', '--method', method, '--value', str(parameters[0]), '--seed', str(parameters[1])]) + options
            start = time.monotonic()
            try:
                proc = subprocess.run(command, cwd=ROOT.parent, capture_output=True, text=True, timeout=args.timeout, check=True)
                result = json.loads(proc.stdout)
                row = dict(case=case, method=method, parameters=parameters, command=command, seconds=time.monotonic()-start, result=result)
            except (subprocess.TimeoutExpired, subprocess.CalledProcessError) as error:
                row = dict(case=case, method=method, parameters=parameters, command=command, seconds=time.monotonic()-start, error=str(error), stderr=str(error.stderr))
            record(row)
            return row
        for name in names:
            options = list(cases[name])
            if args.lookahead is not None:
                if '--lookahead' in options:
                    options[options.index('--lookahead')+1] = str(args.lookahead)
                else:
                    options += ['--lookahead', str(args.lookahead)]
            baseline = run(name, 'exact', [], options)
            if 'error' in baseline:
                report.append(f'| {name} | exact failed/timed out | | | | | | | | | | {baseline["seconds"]:.3f} | |')
                (args.output/'report.md').write_text('\n'.join(report)+'\n')
                continue
            exact = win_rates(baseline['result'])
            actual = sum(exact)/2
            for method in args.methods:
                values = args.samples if method=='sample' else args.pair_percent if method=='pairs' else args.coverage
                for value in values:
                    for seed in range(args.seed, args.seed+(args.repetitions if method=='sample' else 1)):
                        row = run(name, method, [value, seed], options)
                        if 'error' in row:
                            report.append(f'| {name} | {method} failed/timed out | {value} | {seed} | | | | | | | | {row["seconds"]:.3f} | |')
                            continue
                        result = row['result']
                        rates = win_rates(result)
                        conditional = sum(rates)/2
                        if method=='sample':
                            coverage = None
                            intervals = [wilson(p, value) for p in rates]
                            estimate = conditional
                            pairs = '—'
                        else:
                            full = int(baseline['result']['deals_per_seating'])
                            if int(result['full_deals_per_seating']) != full:
                                raise ValueError('full deal count differs from exact solver')
                            coverage = Fraction(int(result['deals_per_seating']), full)
                            intervals = [(p*coverage, p*coverage+1-coverage) for p in rates]
                            estimate = conditional*coverage+(1-coverage)/2
                            if any(not lo <= p <= hi for p,(lo,hi) in zip(exact, intervals)):
                                raise ValueError('exact result outside deterministic bounds')
                            pairs = f'{100*result["pairs_selected"]/result["pairs_total"]:.2f}%'
                        lo, hi = (sum(x[i] for x in intervals)/2 for i in (0,1))
                        error = estimate-actual
                        speedup = baseline['seconds']/row['seconds']
                        record(dict(case=name, method=method, parameters=[value,seed], metric=True, exact_a=float(actual), estimate_a=float(estimate), conditional_a=float(conditional), signed_error_pp=float(100*error), absolute_error_pp=float(100*abs(error)), exact_margin_pp=float(100*(2*actual-1)), estimate_margin_pp=float(100*(2*estimate-1)), exact_by_seat=list(map(float,exact)), conditional_by_seat=list(map(float,rates)), intervals=[[float(x),float(y)] for x,y in intervals], coverage=float(coverage) if coverage is not None else None, speedup=speedup))
                        mass = f'{100*float(coverage):.2f}%' if coverage is not None else '—'
                        report.append(f'| {name} | {method} | {value} | {seed} | {mass} | {pairs} | {100*float(actual):.4f} | {100*float(estimate):.4f} | {100*float(error):+.4f} | {favored(actual)}/{favored(estimate)} | [{100*float(lo):.3f}, {100*float(hi):.3f}] | {row["seconds"]:.3f} | {speedup:.2f}x |')
                        (args.output/'report.md').write_text('\n'.join(report)+'\n')
    (args.output/'report.md').write_text('\n'.join(report)+'\n')
    print(f'Report: {args.output / "report.md"}')


if __name__ == '__main__':
    main()
