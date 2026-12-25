#!/usr/bin/env python3
"""Spread a sampled run across machines over SSH and report it as one run would.

Options not listed below go to `montecarlo` as they are. The binary, decks,
strategies and card catalog are copied to each host, so hosts need only an SSH
login, Python 3 and the same operating system and processor type as the binary.
Every host runs under the limits of resource_limits.py: --max-ram and --num-cpus
apply to each, and without --max-ram each takes its own default.
"""

import argparse
import concurrent.futures
import hashlib
import io
import os
from pathlib import Path
import secrets
import shlex
import subprocess
import sys
import tarfile
import tempfile
import time

import resource_limits

FILE_OPTIONS = ("--deck", "--deck-a", "--deck-b", "--strategy", "--strategy-a", "--strategy-b",
                "--compare-deck", "--compare-strategy", "--sideboarded-deck-a", "--sideboarded-deck-b",
                "--sideboarded-strategy-a", "--sideboarded-strategy-b")
# Never ask for a password, and notice a host that stops answering.
SSH = "ssh -o BatchMode=yes -o ConnectTimeout=10 -o ServerAliveInterval=15 -o ServerAliveCountMax=4"


def data_file(cli, variable, name):
    """Find a data file as the binary would."""
    if os.environ.get(variable):
        return Path(os.environ[variable]).resolve()
    for start in (cli.parent, Path.cwd()):
        for directory in (start, *start.parents):
            if (directory / name).is_file():
                return directory / name
    sys.exit(f"data file {name} not found")


def bundle(cli, options):
    """The files a host needs, as a gzipped tar, and the options naming them there."""
    files = {"cli": cli, "resource_limits.py": Path(resource_limits.__file__),
             "cards.tsv": data_file(cli, "MTG_CARD_CATALOG", "cards.tsv"),
             "strategy.toml": data_file(cli, "MTG_STRATEGY", "strategies/aggro.toml")}
    remote = list(options)
    for index, option in enumerate(options[:-1]):
        if option in FILE_OPTIONS:
            remote[index + 1] = f"file{len(files)}"
            files[remote[index + 1]] = Path(options[index + 1])
    content = io.BytesIO()
    with tarfile.open(fileobj=content, mode="w:gz") as archive:
        for name, path in files.items():
            if not path.is_file():
                sys.exit(f"{path}: no such file")
            archive.add(path.resolve(), arcname=name)
    digest = hashlib.sha256()
    for name, path in sorted(files.items()):
        digest.update(f"{name}\0{path.stat().st_size}\0".encode() + path.read_bytes())
    return content.getvalue(), remote, digest.hexdigest()[:16]


class Host:
    def __init__(self, name, ssh, directory, limits):
        self.name, self.ssh, self.directory, self.limits = name, ssh, directory, limits
        self.rate = None  # games per second

    def shell(self, script, **keywords):
        return subprocess.run([*self.ssh, self.name, script], capture_output=True, **keywords)

    def copy(self, archive):
        directory = shlex.quote(self.directory)
        result = self.shell(f"mkdir -p {directory} && tar -xzf - -C {directory}", input=archive)
        if result.returncode:
            raise RuntimeError(result.stderr.decode(errors="replace").strip())

    def play(self, options, first, games):
        """Return the shard text for `games` games from `first`."""
        command = shlex.join(["env", "MTG_CARD_CATALOG=cards.tsv", "MTG_STRATEGY=strategy.toml",
                              "python3", "resource_limits.py", "./cli", *self.limits,
                              "montecarlo", *options,
                              "--from-game", str(first), "--games", str(games)])
        start = time.monotonic()
        result = self.shell(f"cd {shlex.quote(self.directory)} && {command}")
        if result.returncode:
            raise RuntimeError(result.stderr.decode(errors="replace").strip())
        self.rate = games / max(time.monotonic() - start, 1e-6)
        return result.stdout


def split(ranges, hosts, probe):
    """Give each host a list of ranges. Unmeasured hosts get `probe` games each;
    otherwise all games are shared in proportion to speed."""
    ranges = [list(item) for item in ranges]
    total = sum(games for _, games in ranges)
    unmeasured = [host for host in hosts if host.rate is None]
    if unmeasured:
        shares = [(host, probe) for host in unmeasured]
    else:
        speed = sum(host.rate for host in hosts)
        shares = [(host, round(total * host.rate / speed)) for host in hosts]
        # Rounding must not leave games unassigned.
        shares[-1] = (shares[-1][0], total)
    work = []
    for host, share in shares:
        while share > 0 and ranges:
            first, games = ranges[0]
            taken = min(share, games)
            work.append((host, first, taken))
            share -= taken
            ranges[0] = [first + taken, games - taken]
            if ranges[0][1] == 0:
                del ranges[0]
    return work


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--hosts", required=True, type=Path,
                        help="file with one SSH destination per line; # starts a comment")
    parser.add_argument("--cli", required=True, type=Path, help="the dafny-cli binary to run")
    parser.add_argument("--remote-dir", default=".cache/mtg-montecarlo",
                        help="where to copy files, relative to the remote home (default %(default)s)")
    parser.add_argument("--ssh", default=SSH, help="the SSH command (default: %(default)s)")
    parser.add_argument("--probe-games", type=int, default=256,
                        help="games that time each host before the rest is shared (default %(default)s)")
    parser.add_argument("--max-ram", help="memory limit on every host, e.g. 8G")
    parser.add_argument("--num-cpus", type=resource_limits.positive_count, help="CPU limit on every host")
    arguments, options = parser.parse_known_args()
    limits = []
    if arguments.max_ram is not None:
        try:
            resource_limits.memory_bytes(arguments.max_ram)
        except argparse.ArgumentTypeError as error:
            parser.error(f"--max-ram: {error}")
        limits += ["--max-ram", arguments.max_ram]
    if arguments.num_cpus is not None:
        limits += ["--num-cpus", str(arguments.num_cpus)]
    if "--seed" not in options:
        options += ["--seed", str(secrets.randbits(63))]
    names = [line.split("#")[0].strip() for line in arguments.hosts.read_text().splitlines()]
    names = list(dict.fromkeys(name for name in names if name))
    if not names:
        sys.exit(f"{arguments.hosts} names no hosts")
    cli = arguments.cli.resolve()
    archive, remote_options, digest = bundle(cli, options)
    ssh = shlex.split(arguments.ssh)
    hosts = [Host(name, ssh, f"{arguments.remote_dir}/{digest}", limits) for name in names]

    def local(*extra):
        return subprocess.run([str(cli), "montecarlo", *options, *extra], capture_output=True)

    with tempfile.TemporaryDirectory(prefix="mtg-shards-") as temporary, \
            concurrent.futures.ThreadPoolExecutor(len(hosts)) as pool:
        shards = []

        def missing(files):
            result = local("--plan", *(word for path in files for word in ("--merge", path)))
            if result.returncode:
                raise ValueError(result.stderr.decode(errors="replace").strip())
            return [(int(fields[1]), int(fields[3]))
                    for fields in (line.split() for line in result.stdout.decode().splitlines())]

        def drop(host, reason):
            if host in hosts:
                hosts.remove(host)
                print(f"Dropping {host.name}: {reason}", file=sys.stderr)

        # Rejects bad options before any host is contacted.
        try:
            ranges = missing(shards)
        except ValueError as error:
            sys.exit(str(error))
        for host, copied in [(host, pool.submit(host.copy, archive)) for host in hosts]:
            try:
                copied.result()
            except (OSError, RuntimeError) as error:
                drop(host, error)

        def play(host, items):
            results = []
            for first, games in items:
                try:
                    results.append((first, games, host.play(remote_options, first, games)))
                except (OSError, RuntimeError) as error:
                    return results, error
            return results, None

        while ranges:
            if not hosts:
                sys.exit("No host is left to play the remaining games.")
            work = {}
            for host, first, games in split(ranges, hosts, arguments.probe_games):
                work.setdefault(host, []).append((first, games))
            running = {pool.submit(play, host, items): host for host, items in work.items()}
            for future in concurrent.futures.as_completed(running):
                host = running[future]
                results, error = future.result()
                for first, games, text in results:
                    path = str(Path(temporary) / f"{first}.shard")
                    Path(path).write_bytes(text)
                    try:
                        missing([path])
                    except ValueError as invalid:
                        error = invalid
                        continue
                    shards.append(path)
                    print(f"{host.name}: played {games} games from {first}", file=sys.stderr)
                if error:
                    drop(host, error)
            ranges = missing(shards)

        result = local(*(word for path in shards for word in ("--merge", path)))
        sys.stderr.buffer.write(result.stderr)
        sys.stdout.buffer.write(result.stdout)
        return result.returncode


if __name__ == "__main__":
    sys.exit(main())
