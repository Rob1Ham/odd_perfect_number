"""Exclude 101 and 107 as least cofactor primes outside 41 and 61.

For at most two prime factors above 10^8, three actual source components
have independent square classes. For at least three, the exact index bounds
leave four more specified small primes; four independent sources then exceed
the remaining three slots. Run with python-flint and a C++17 compiler.
"""
from collections import Counter
from itertools import product
from math import prod

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, character_rows, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_mid_companions import CUTOFF, FIXED, component_factors, index_intervals


BATCHES = {
    107: {113: 3, 149: 1},
    101: {107: 2, 113: 1, 149: 75},
}


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    tuples = {}
    for z, batches in BATCHES.items():
        surviving, visited, endpoint = index_intervals(z)
        # Every survivor exhausts all four small places besides 41 and 61.
        assert all(slots == 0 and len(row) == 4 and row[0] == z for row, slots in surviving)
        tuples[z] = [row for row, _ in surviving]
        assert Counter(row[1] for row in tuples[z]) == batches
        print(f'{z}: {len(surviving)} index tuples ({visited} prefixes, endpoint {endpoint}).',
              flush=True)

    # If at most two are large, up to seven small opening labels leave
    # at most eleven doublings. In each surviving tuple six primes are fixed,
    # so at most twelve doublings remain.
    low_height = fmpz(1170 * prod(FIXED) * max(BATCHES) * CUTOFF**4)**2048
    largest_product = max(prod(row) for group in tuples.values() for row in group)
    tuple_height = fmpz(1170 * prod(FIXED) * largest_product)**4096
    height = max(low_height, tuple_height)
    second_primes = set().union(*BATCHES.values())
    factors = component_factors({*FIXED, *BATCHES, *second_primes, 579281, 21491},
                                height, min(BATCHES))
    characters = character_moduli(prime_flags(1000), count=128)
    for p, small in ((41, (5, 579281)), (61, (5, 131, 21491))):
        assert all(fmpz(q).is_prime() for q in small)
        assert (p**5 - 1) // (p-1) == prod(small)

    for z, batches in BATCHES.items():
        # The scan at 61 selects a prime divisor of the length that is 5 mod 6.
        # At index five, 21491 is compulsory and supplies a replacement source.
        expected = {41: [(5, (579281,))], 61: [(5, (131, 21491))]}
        groups = {}
        for p in (*FIXED, z, 579281, 21491):
            rows, smooth = character_rows(p, factors[p], (*FIXED, z), z, 6, characters)
            assert rows and smooth == expected.get(p, []), (z, p, smooth)
            groups[p] = rows
        for first, second in product((41, 579281), (61, 21491)):
            independent_selections(groups[first], groups[second], groups[z], [])
        print(f'{z}: three source rows force at least three primes above {CUTOFF}.', flush=True)

        # Allow the union of all small-prime sets across the tuples for this z.
        # This can only admit extra rows. Pool every possible second prime's
        # rows as the fourth source; the actual tuple chooses one of these.
        permitted = set(FIXED).union(*tuples[z])
        sources = (*FIXED, z, *batches)
        assert len(set(sources)) == len(sources)
        groups = {}
        for p in sources:
            rows, smooth = character_rows(p, factors[p], permitted, z, 0, characters)
            assert rows and not smooth, (z, p, smooth)
            groups[p] = rows
        pooled = [row for q in batches for row in groups[q]]
        independent_selections(groups[41], groups[61], groups[z], pooled)
        print(f'{z}: the union of {len(tuples[z])} tuples with second primes {sorted(batches)} '
              f'requires four large primes, with room for three.', flush=True)

    print('Including the prior companion exclusions and the separate 41-and-47 replay, '
          'the possible least companions are 53, 59, 71, 83, and 89.', flush=True)


if __name__ == '__main__':
    verify()
