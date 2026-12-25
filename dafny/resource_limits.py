"""Apply Linux resource limits before starting a compiled solver. Memory is always limited."""

import argparse
import os
from pathlib import Path
import re
import resource
import sys

# Address space allowed per state of the layer budget. Filling both layers cost up
# to 1.4 KiB per budgeted state (Go; 1.0 KiB Rust), so this is a 3x margin. The
# rest is for what the budget does not cover: the opening hands, which alone can
# pass 4 GiB in Go on wide matchups, and allocator and runtime reservations.
# It does not guarantee that a run fits.
BYTES_PER_STATE = 4096


def positive_count(value):
    count = int(value)
    if count <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return count


def memory_bytes(value):
    match = re.fullmatch(r"([1-9][0-9]*)([KMGT](?:i?B)?|B)?", value, re.IGNORECASE)
    if match is None:
        raise argparse.ArgumentTypeError("expected a positive size, for example 8G or 512M")
    count, unit = match.groups()
    unit = unit[0].upper() if unit else "G"
    return int(count) * (1024 ** "BKMGT".index(unit))


def memory_capacity():
    """Find the smallest physical, inherited, or cgroup memory limit."""
    limits = [os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")]
    limits.extend(bound for bound in resource.getrlimit(resource.RLIMIT_AS)
                  if bound != resource.RLIM_INFINITY)
    for line in Path("/proc/self/cgroup").read_text().splitlines():
        _, controllers, group = line.split(":", 2)
        if not controllers:
            root, filename = Path("/sys/fs/cgroup"), "memory.max"
        elif "memory" in controllers.split(","):
            root, filename = Path("/sys/fs/cgroup/memory"), "memory.limit_in_bytes"
        else:
            continue
        directory = root / group.lstrip("/")
        while directory == root or root in directory.parents:
            try:
                value = (directory / filename).read_text().strip()
                if value != "max":
                    limits.append(int(value))
            except FileNotFoundError:
                pass
            directory = directory.parent
    return min(limits)


def default_memory_limit():
    """Leave a quarter of the capacity, and whatever other processes are using, to the system."""
    meminfo = Path("/proc/meminfo").read_text()
    available = int(re.search(r"^MemAvailable:\s+(\d+) kB$", meminfo, re.MULTILINE).group(1)) * 1024
    return min(memory_capacity() * 3 // 4, available)


def main():
    binary, *arguments = sys.argv[1:]
    parser = argparse.ArgumentParser(add_help=False, allow_abbrev=False)
    parser.add_argument("--num-cpus", type=positive_count)
    parser.add_argument("--max-ram", type=memory_bytes)
    options, arguments = parser.parse_known_args(arguments)

    try:
        if options.num_cpus is not None:
            available = sorted(os.sched_getaffinity(0))
            if options.num_cpus > len(available):
                parser.error(f"--num-cpus {options.num_cpus} exceeds the {len(available)} CPUs available to this process")
            selected = available[:options.num_cpus]
            os.sched_setaffinity(0, selected)
            os.environ["GOMAXPROCS"] = str(len(selected))
        limit = options.max_ram
        if limit is None:
            limit = default_memory_limit()
        elif limit > (capacity := memory_capacity()):
            parser.error(f"--max-ram requests {limit:,} bytes, exceeding the available limit of {capacity:,} bytes ({capacity / 1024**3:.2f} GiB)")
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
        # Give the Go garbage collector a target below the hard address-space limit.
        os.environ["GOMEMLIMIT"] = f"{limit * 3 // 4}B"
        # Past this many states a layer, the solver reports ranges instead of running out.
        os.environ.setdefault("MTG_MAX_STATES", str(limit // BYTES_PER_STATE))
    except (OSError, ValueError, OverflowError) as error:
        parser.error(f"could not apply resource limits: {error}")

    try:
        os.execv(binary, [binary, *arguments])
    except OSError as error:
        parser.error(f"could not start solver under resource limits: {error}")


if __name__ == "__main__":
    main()
