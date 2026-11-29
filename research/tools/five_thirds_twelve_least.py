"""Bound the least prime other than 61 in a twelve-prime two-residue cofactor.

Requires python-flint and a C++17 compiler. The bound of 89 is independent
of the separate exclusion for 41.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, character_rows, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import TARGET, component_cap, index, limit


def verify():
    cutoff = 10**8
    primes = [q for q in range(5, 505, 6) if fmpz(q).is_prime()]
    assert index(61) * Fraction(20, 19) > TARGET and limit(61) < TARGET
    # The least outsider z is >=23. For z>=137 even the eight smallest
    # permitted primes cannot fill the deficit. For z>=107 two above the
    # cutoff leave at most six further ordinary primes.
    assert limit(61) * prod(limit(q) for q in [p for p in primes if p >= 137][:8]) < TARGET
    assert limit(61) * prod(limit(q) for q in [p for p in primes if p >= 107][:6]) * limit(cutoff)**2 < TARGET
    cases = [q for q in primes if 101 <= q < 137]
    assert cases == [101, 107, 113, 131]
    # At most one large prime permits retaining 61,z and up to six further
    # small primes in Nielsen's estimate. With t<=9 primes this leaves
    # at most 2t-(t-1)<=10 doublings.
    one_large_height = fmpz(1170 * 61 * max(cases) * cutoff**6)**1024
    # With z=101 and exactly two primes above the cutoff, either 107 is
    # the next smallest or the five smallest other bases cannot fill the gap.
    after_101 = [q for q in primes if q > 101]
    initial = limit(61) * limit(101)
    assert after_101[0] == 107
    assert initial * prod(map(limit, after_101[1:6])) * limit(cutoff)**2 < TARGET
    assert initial * prod(map(limit, after_101[:4])) * limit(cutoff)**3 < TARGET
    # Retain 61,101,107 and up to four other small primes. Then at least
    # t-2 labels are retained in a support of t<=9; 2t-(t-2)<=11.
    two_large_height = fmpz(1170 * 61 * 101 * 107 * cutoff**4)**2048
    height = max(one_large_height, two_large_height)
    bases = {61, *cases, 21491, 973001}
    factors = defaultdict(list)
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'factors'
        source = Path(__file__).with_name('five_thirds_component_factors.cpp')
        run(['c++', '-O3', '-std=c++17', str(source), '-o', str(binary)], check=True)
        args = [str(binary), str(cutoff)]
        for p in sorted(bases):
            args.extend(map(str, (p, component_cap(height, p), min(cases))))
        for line in run(args, capture_output=True, text=True, check=True).stdout.splitlines():
            p, ell, *small = map(int, line.split())
            if 41 not in small and 47 not in small and (p != 61 or ell % 6 == 5):
                factors[p].append((ell, small))
    for p, output in [(61, (5,131,21491)), (131, (5,61,973001))]:
        assert (p**5-1)//(p-1) == prod(output) and all(fmpz(q).is_prime() for q in output)
    chars = character_moduli(prime_flags(1000), count=128)
    for z in cases:
        first = (61, 21491)
        second = (131, 973001) if z == 131 else (z,)
        groups = {}
        for p in {*first, *second}:
            rows, smooth = character_rows(p, factors[p], (61, z), z, 7, chars)
            expected = {
                61: [(5, (21491,) if z == 131 else (131,21491))],
                131: [(5, (973001,))],
            }.get(p, [])
            assert rows and smooth == expected, (z, p, smooth)
            groups[p] = set(rows)
        for a, b in product(first, second):
            assert a != b and groups[a].isdisjoint(groups[b])
        print(f'At least two cofactor primes exceed {cutoff} when the least ordinary prime is {z}.')
    # Two large primes would give at most two independent square classes.
    # A smooth component at 61 is again replaced by its forced prime 21491.
    groups = {}
    for p in (61, 21491, 101, 107):
        rows, smooth = character_rows(p, factors[p], (61,101,107), 101, 6, chars)
        assert rows and smooth == ([(5, (131,21491))] if p == 61 else [])
        groups[p] = rows
    for first in (61, 21491):
        independent_selections(groups[101], groups[107], groups[first], [])
    print('At 101, two large primes force the next ordinary base to be 107, '
          'and the three component sources require a third large prime.')
    possible = [q for q in primes if 23 <= q <= 89]
    print('The index and component checks leave', possible, 'before the separate 41 exclusion.')
    return possible


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    verify()
