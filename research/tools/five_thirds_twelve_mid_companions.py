"""Exclude least companions 113, 131, 137, 149 and 167 of 41 and 61.

The cofactor has index 65/61, at most nine prime factors, and only 61 is
1 modulo three. This checks both possible counts of primes above 10^8.
Run with ordinary Python, python-flint, and a C++17 compiler.
"""
from collections import defaultdict
from itertools import product
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, character_rows, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import TARGET, component_cap, index, limit


FIXED = (41, 61)
COMPANIONS = (131, 137, 149, 167)
CUTOFF = 10**8


def index_intervals(companion):
    """Return all surviving prefixes and the size of the exact sorted-prime search."""
    lower = prod(index(p) for p in (*FIXED, companion))
    upper = prod(limit(p) for p in (*FIXED, companion)) * limit(CUTOFF)**3
    surviving = []
    visited = 0
    largest_endpoint = 0

    def visit(prefix, low, high, slots):
        nonlocal visited, largest_endpoint
        visited += 1
        if low > TARGET:
            return
        if high >= TARGET:
            surviving.append((prefix, slots))
            return
        if slots == 0:
            return
        # With next prime p, at most slots new factors contribute at most H(p)^slots.
        # Bernoulli gives H(p)^slots <= p/(p-slots) for p>slots.
        endpoint = int(slots * TARGET / (TARGET - high))
        largest_endpoint = max(largest_endpoint, endpoint)
        for p in range(prefix[-1] + 6, endpoint + 1, 6):
            if fmpz(p).is_prime():
                visit((*prefix, p), low * index(p), high * limit(p), slots - 1)

    # Reserving three primes above the cutoff leaves room for three beyond 41,61,z.
    visit((companion,), lower, upper, 3)
    return surviving, visited, largest_endpoint


def component_factors(bases, height, minimum):
    factors = defaultdict(list)
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'factors'
        source = Path(__file__).with_name('five_thirds_component_factors.cpp')
        run(['c++', '-std=c++17', '-O3', str(source), '-o', str(binary)], check=True)
        args = [str(binary), str(CUTOFF)]
        for p in sorted(bases):
            args.extend(map(str, (p, component_cap(height, p), minimum)))
        for line in run(args, capture_output=True, text=True, check=True).stdout.splitlines():
            p, ell, *small = map(int, line.split())
            # Below z only 41 and 61 can be cofactor primes. The generic
            # scanner also permits 47, so discard any such row here.
            if 47 in small or (p == 61 and ell % 6 != 5):
                continue
            factors[p].append((ell, small))
    return factors


def verify_companion_113():
    z = 113
    surviving, _, _ = index_intervals(z)
    assert surviving == [((113, 131, 239, 647), 0)]
    prefix = (*FIXED, *surviving[0][0])
    assert prod(limit(p) for p in prefix) < TARGET
    assert TARGET < prod(limit(p) for p in prefix) * limit(CUTOFF)

    # With at most two large primes the seven-opening bound applies. With
    # three, the unique interval already specifies six opening primes.
    low_count_height = fmpz(1170 * prod(FIXED) * z * CUTOFF**4)**2048
    tuple_height = fmpz(1170 * prod(prefix))**4096
    assert tuple_height <= low_count_height
    factors = component_factors({41, 61, 113, 131, 579281, 21491}, low_count_height, z)
    characters = character_moduli(prime_flags(1000), count=128)

    # First force three large primes. If length five is used at 61, both
    # 131 and 21491 are compulsory, and 21491 supplies a new source.
    expected = {41: [(5, (579281,))], 61: [(5, (131, 21491))]}
    groups = {}
    for p in (41, 61, z, 579281, 21491):
        rows, smooth = character_rows(p, factors[p], (*FIXED, z), z, 6, characters)
        assert rows and smooth == expected.get(p, []), (z, p, smooth)
        groups[p] = rows
    for first, second in product((41, 579281), (61, 21491)):
        independent_selections(groups[first], groups[second], groups[z], [])
    print('113: at least three primes exceed the cutoff.', flush=True)

    # Six identified primes occupy the other six slots. Consequently every
    # small output besides 5 and 13 must belong to this exact prefix.
    groups = {}
    for p in (41, 61, 113, 131):
        rows, smooth = character_rows(p, factors[p], prefix, z, 0, characters)
        assert rows and not smooth, (prefix, p, smooth)
        groups[p] = rows
    independent_selections(groups[41], groups[61], groups[113], groups[131])
    print('113: the only index tuple requires four primes above the cutoff '
          'and has room for three.', flush=True)


def verify():
    for z in COMPANIONS:
        survivors, visited, endpoint = index_intervals(z)
        assert not survivors, (z, survivors)
        print(f'{z}: no three-large-prime index interval ({visited} prefixes, '
              f'largest endpoint {endpoint}).', flush=True)
    control, visited, endpoint = index_intervals(113)
    assert control == [((113, 131, 239, 647), 0)]
    print(f'At 113 the index test admits {control[0][0]} ({visited} prefixes, '
          f'largest endpoint {endpoint}).', flush=True)

    # If at most two of t<=9 primes exceed the cutoff, retaining 41,61,z
    # and up to four more small primes retains at least t-2 opening labels.
    # Therefore there are at most 2*t-(t-2)<=11 remaining label doublings.
    height = fmpz(1170 * prod(FIXED) * max(COMPANIONS) * CUTOFF**4)**2048
    replacement = {41: 579281, 61: 21491, 131: 973001}
    for p, small in [(41, (5, 579281)), (61, (5, 131, 21491)), (131, (5, 61, 973001))]:
        assert all(fmpz(q).is_prime() for q in small)
        assert (p**5 - 1) // (p-1) == prod(small)
    factors = component_factors({*FIXED, *COMPANIONS, *replacement.values()}, height, min(COMPANIONS))
    characters = character_moduli(prime_flags(1000), count=128)

    for z in COMPANIONS:
        # At 61 some prime divisor of the actual length is 5 mod 6. When
        # that divisor is 5 it forces 131 and 21491. Only z=131 permits it.
        choices = [(41, 579281), (61, 21491) if z == 131 else (61,),
                   (131, 973001) if z == 131 else (z,)]
        expected_smooth = {41: [(5, (579281,))]}
        if z == 131:
            expected_smooth.update({61: [(5, (21491,))], 131: [(5, (973001,))]})
        groups = {}
        for p in sorted(set().union(*choices)):
            rows, smooth = character_rows(p, factors[p], (*FIXED, z), z, 6, characters)
            assert rows and smooth == expected_smooth.get(p, []), (z, p, smooth)
            groups[p] = rows
        for a, b, c in product(*choices):
            assert len({a, b, c}) == 3
            independent_selections(groups[a], groups[b], groups[c], [])
        print(f'{z}: the three sources require three primes above {CUTOFF}.', flush=True)

    verify_companion_113()

    # Combine with the separate tail check in five_thirds_twelve_companions.py.
    remaining = [p for p in range(47, 113, 6) if fmpz(p).is_prime()]
    print('After the upper-tail and middle-companion checks, possible least companions are',
          remaining, flush=True)
    print('Including the separate 41-and-47 exclusion leaves',
          [p for p in remaining if p != 47], flush=True)
    return remaining


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    verify()
