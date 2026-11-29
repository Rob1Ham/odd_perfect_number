"""Exclude 59, 71, 83 and 89 as least cofactor primes outside 41 and 61.

Assume the two-residue 5/3 branch and at most twelve prime factors in 5d.
For at most two cofactor primes above 10^8, a three-source character test
requires three. With at least three above 10^8, the index intervals specify
six small primes. Four independent component signatures then require four
more. The preceding companion checks and this replay leave least prime 53.

Run with ordinary Python, python-flint and a C++17 compiler.
"""

from collections import defaultdict
from itertools import combinations, product
from math import prod
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_mid_companions import CUTOFF, FIXED, index_intervals
from five_thirds_twelve_pairs import component_cap, write_group
from five_thirds_twelve_rank_five import quadratic_signature, reduced_residue


# Number of index tuples, distinct second primes, and accepted fourth-source rows.
FAMILIES = {89: (51, 6, 8338), 83: (4832, 7, 9808), 71: (1861, 9, 11913),
            59: (61684, 16, 19491)}
TUPLE_SCREEN = 5_000_000
SMOOTH = {41: (5, 579281), 61: (5, 131, 21491)}


def index_tuples():
    groups = {}
    for z, (count, second_count, _) in FAMILIES.items():
        survivors, visited, endpoint = index_intervals(z)
        assert len(survivors) == count
        assert all(slots == 0 and len(row) == 4 and row[0] == z for row, slots in survivors)
        rows = [row for row, _ in survivors]
        assert len(set(rows)) == count and len({row[1] for row in rows}) == second_count
        assert max(row[-1] for row in rows) <= endpoint <= TUPLE_SCREEN < CUTOFF
        print(f'{z}: {count} index tuples after {visited} prefixes, '
              f'{second_count} different second primes.', flush=True)
        groups[z] = rows
    return groups


def scan(scanner, bases, cutoff, height, characters, *, minimum=min(FAMILIES), excluded=(47,)):
    """Record the small factors and the stripped quadratic character vector."""
    caps = {p: component_cap(height, p) for p in sorted(bases)}
    args = [str(scanner), str(cutoff)]
    for p, cap in caps.items():
        args.extend(map(str, (p, cap, minimum)))
    modulus = fmpz(prod(q for q, _ in characters))
    groups = defaultdict(list)
    previous = (0, 0)
    with Popen(args, stdout=PIPE, text=True) as process:
        for line in process.stdout:
            p, ell, *small = map(int, line.split())
            assert previous < (p, ell) and 5 <= ell <= caps[p] and fmpz(ell).is_prime()
            previous = (p, ell)
            assert small == sorted(set(small)) and all(q <= cutoff and fmpz(q).is_prime() for q in small)
            # Companion runs exclude 47 by default; a global least-prime
            # case supplies its own exclusions. At 61 choose an index 5 mod 6.
            if any(q in excluded for q in small) or (p == 61 and ell % 6 != 5):
                continue
            residue = reduced_residue(p, ell, small, modulus)
            if residue == 1:
                value = (fmpz(p)**ell - 1) // (p - 1)
                for q in small:
                    assert value % q == 0
                    while value % q == 0:
                        value //= q
                assert value == 1  # Classify this row as genuinely smooth.
                vector = 0
            else:
                vector = quadratic_signature(residue, characters)
            groups[p].append((ell, tuple(small), vector))
        assert process.wait() == 0
    assert set(groups) == set(bases)
    return groups


def select_groups(raw, sources, least, accept):
    known = {5, 13, *FIXED, least}
    groups = {}
    smooth = []
    for p in sources:
        vectors = []
        for ell, small, vector in raw[p]:
            others = tuple(q for q in small if q not in known)
            if not accept(p, others):
                continue
            if vector:
                vectors.append(vector)
            else:
                smooth.append((p, ell, small))
        assert vectors
        groups[p] = vectors
    return groups, smooth


def force_three(scanner, characters):
    # For t <= 9 with at most two large primes, keep 41,61,z and up to four
    # other small openings. At most eleven label doublings remain.
    height = fmpz(1170 * prod(FIXED) * max(FAMILIES) * CUTOFF**4)**2048
    raw = scan(scanner, {*FIXED, *FAMILIES, 579281, 21491}, CUTOFF, height, characters)
    for z in FAMILIES:
        sources = (41, 61, z, 579281, 21491)
        def permitted(_p, others):
            return len(others) <= 6 and all(q >= z and q % 3 == 2 for q in others)
        groups, smooth = select_groups(raw, sources, z, permitted)
        assert smooth == [(p, 5, factors) for p, factors in SMOOTH.items()]
        for a, b in product((41, 579281), (61, 21491)):
            assert len({a, b, z}) == 3
            independent_selections(groups[a], groups[b], groups[z], [])
        print(f'{z}: each choice of three actual sources requires three primes above {CUTOFF}.',
              flush=True)


def compatible_subsets(tuples):
    """Possible extra small factors, keeping the second prime of each tuple."""
    by_second = defaultdict(set)
    for _, a, b, c in tuples:
        for size in range(4):
            by_second[a].update(combinations((a, b, c), size))
    return by_second, set().union(*by_second.values())


def exclude_tuples(scanner, checker, directory, tuples, characters):
    # With three large primes, a surviving tuple and 41,61 use the six
    # remaining places. Every permissible small cofactor prime is therefore
    # <= TUPLE_SCREEN. The other three primes still exceed CUTOFF.
    greatest_product = max(prod(row) for group in tuples.values() for row in group)
    height = fmpz(1170 * prod(FIXED) * greatest_product)**4096
    second_primes = {row[1] for group in tuples.values() for row in group}
    raw = scan(scanner, {*FIXED, *FAMILIES, *second_primes, 579281},
               TUPLE_SCREEN, height, characters)
    for z, rows in tuples.items():
        by_second, allowed = compatible_subsets(rows)
        sources = [41, 61, z, *sorted(by_second)]
        replacements = [row for row in rows if 579281 in row]
        assert replacements == ([(59, 197, 9413, 579281)] if z == 59 else [])
        if replacements:
            sources.append(579281)
        assert len(set(sources)) == len(sources)

        def permitted(p, others):
            # A second source may use only a tuple in which it really is
            # second. Pooling distinct tuples admits additional choices.
            return others in by_second.get(p, allowed)

        groups, smooth = select_groups(raw, sources, z, permitted)
        assert smooth == ([(41, 5, SMOOTH[41])] if replacements else [])
        fourth = [vector for p in by_second for vector in groups[p]]
        assert len(fourth) == FAMILIES[z][2]
        for p in (41, 61, z, *([579281] if replacements else [])):
            write_group(directory / str(p), groups[p])
        write_group(directory / 'fourth', fourth)
        for first in ([41, 579281] if replacements else [41]):
            run([checker, directory / str(first), directory / '61', directory / str(z),
                 directory / 'fourth'], check=True)
        print(f'{z}: all {len(rows)} tuples excluded using {len(fourth)} fourth-source rows.',
              flush=True)


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for p, factors in SMOOTH.items():
        assert all(fmpz(q).is_prime() for q in factors)
        assert (p**5 - 1) // (p - 1) == prod(factors)
    tuples = index_tuples()
    characters = character_moduli(prime_flags(1000), count=128)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner, checker = work / 'scan', work / 'compare'
        for filename, binary in [('five_thirds_component_factors.cpp', scanner),
                                 ('five_thirds_character_pairs.cpp', checker)]:
            run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                 Path(__file__).with_name(filename), '-o', binary], check=True)
        force_three(scanner, characters)
        exclude_tuples(scanner, checker, work, tuples, characters)
    print('59, 71, 83 and 89 are excluded. With the earlier companion checks, '
          'a twelve-prime two-residue witness containing 41 requires least companion 53.')


if __name__ == '__main__':
    verify()
