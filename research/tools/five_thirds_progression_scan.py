"""Enumerate prime divisors of the base-61 or base-23 prime-length geometric sum through an inclusive cutoff.

The C++ scanner sieves all potential prime divisors in their order progression.
The wrapper independently verifies primality and divisibility of every output
with Python integer arithmetic. A row containing only its length has no hits.
"""

import argparse
from math import isqrt
import os
from pathlib import Path
import shlex
import subprocess
from tempfile import TemporaryDirectory

MAX_BOUND = 500363689985


def _prime(n):
    return n == 2 or (n > 2 and n % 2 == 1 and
                      all(n % d for d in range(3, isqrt(n) + 1, 2)))


def scan_lengths(lengths, bound=MAX_BOUND, *, base=61, on_row=None):
    """Return a dictionary of prime lengths to tuples of distinct prime factors."""
    lengths = list(dict.fromkeys(lengths))
    if not isinstance(bound, int) or not 0 <= bound <= MAX_BOUND:
        raise ValueError(f"bound must be between 0 and {MAX_BOUND}, inclusive")
    if base not in (23, 61):
        raise ValueError("base must be 23 or 61")
    max_length = 11657 if base == 23 else 11057
    if any(not isinstance(n, int) or n > max_length or not _prime(n) for n in lengths):
        raise ValueError(f"lengths must be primes through {max_length}")
    rows = {}
    if not lengths:
        return rows
    with TemporaryDirectory() as directory:
        program = Path(directory) / "scan"
        compiler = shlex.split(os.environ.get("CXX", "c++"))
        subprocess.run([*compiler, "-O3", "-std=c++17", str(Path(__file__).with_suffix(".cpp")),
                        "-o", str(program)], check=True)
        base_option = ["--base23"] if base == 23 else []
        command = [str(program), *base_option, str(bound), *map(str, lengths)]
        with subprocess.Popen(command, stdout=subprocess.PIPE, text=True) as process:
            for line in process.stdout:
                n, *factors = map(int, line.split())
                if len(rows) >= len(lengths) or n != lengths[len(rows)]:
                    raise ValueError(f"unexpected length {n} in scanner output")
                if factors != sorted(set(factors)):
                    raise ValueError(f"unordered or repeated factor at length {n}")
                for q in factors:
                    divides = (n % q == 0) if (base - 1) % q == 0 else pow(base, n, q) == 1
                    if not (2 <= q <= bound and _prime(q) and divides):
                        raise ValueError(f"invalid factor {q} at length {n}")
                rows[n] = tuple(factors)
                if on_row is not None:
                    on_row(n, rows[n])
            if process.wait():
                raise subprocess.CalledProcessError(process.returncode, command)
    if len(rows) != len(lengths):
        raise ValueError("scanner returned an incomplete set of lengths")
    return rows


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("lengths", type=int, nargs="+")
    parser.add_argument("--bound", type=int, default=MAX_BOUND)
    parser.add_argument("--base", type=int, choices=(23, 61), default=61)
    args = parser.parse_args()
    scan_lengths(args.lengths, args.bound, base=args.base, on_row=lambda n, qs: print(n, *qs, flush=True))
