"""Bound the two additional small primes in a twelve-prime 5/3 witness with 41 and 47.

Requires python-flint and a C++17 compiler. The default verifies the least-prime
bound first. Use --write-pairs PATH to export every pair passing the final
index comparisons and the proved large-prime requirements.
"""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from fractions import Fraction
from math import log2, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import (
    CUTOFF, character_moduli, character_rows, independent_selections, verify_least_prime_bound,
)
from five_thirds_twelve_fixed import prime_flags


FIXED = (41, 47, 61)
TARGET = Fraction(65, 61)


def limit(p):
    return Fraction(p, p - 1)


def index(p, exponent=4):
    return Fraction((p**(exponent + 1) - 1) // (p - 1), p**exponent)


def component_cap(height, p):
    """First positive L with 18*p^(2L) > height, with cap zero at height zero."""
    if not height:
        return 0
    # This estimate saves raising p to unnecessarily large powers. The
    # adjacent integer comparisons below establish the returned cap exactly.
    cap = max(1, int((height.bit_length() - 1 - log2(18)) / (2 * log2(int(p)))) + 1)
    square = fmpz(p)**2
    power = 18 * square**cap
    while power <= height:
        power *= square
        cap += 1
    while cap > 1 and power > height * square:
        power //= square
        cap -= 1
    return cap


def write_group(path, rows):
    with path.open('w') as stream:
        stream.write(f'{len(rows)}\n')
        for vector in rows:
            stream.write(f'{vector >> 64} {vector % (1 << 64)}\n')


def sieved_groups(scanner, cutoff, height, floors, characters, accept=None):
    args = [str(scanner), str(cutoff)]
    for p, floor in floors.items():
        args.extend(map(str, (p, component_cap(height, p), floor)))
    components = defaultdict(list)
    for line in run(args, capture_output=True, text=True, check=True).stdout.splitlines():
        p, ell, *factors = map(int, line.split())
        assert p in floors
        if accept is None or accept(p, factors):
            components[p].append((ell, factors))
    assert set(components) == set(floors)
    return {p: character_rows(p, components[p], FIXED, floor, 6, characters)
            for p, floor in floors.items()}


def verify_band(candidates, opening_product, replacement, characters, scanner, binary, work,
                cutoff=CUTOFF, accept=None):
    """Four independent rows need four primes above the indicated cutoff."""
    height = fmpz(1170 * prod(FIXED) * opening_product)**4096
    minimum = candidates[0]
    floors = {p: minimum for p in (*FIXED, 579281, *replacement.values())}
    floors.update({x: x for x in candidates})
    groups = sieved_groups(scanner, cutoff, height, floors, characters, accept)
    for p in (*FIXED, 579281):
        rows, smooth = groups[p]
        assert smooth == ([(5, (579281,))] if p == 41 else [])
        write_group(work / str(p), rows)

    pooled = []
    replacements = set()
    for x in candidates:
        rows, smooth = groups[x]  # x is the least outside prime.
        pooled.extend(rows)
        for ell, factors in smooth:
            source = replacement.get((x, ell))
            assert source in factors and source not in {*FIXED, 579281, x}
            assert fmpz(source).is_prime()
            replacements.add(source)
    assert replacements == set(replacement.values())
    for p in sorted(replacements):
        rows, smooth = groups[p]
        assert not smooth
        pooled.extend(rows)
    write_group(work / 'fourth', pooled)
    print(f'Range {minimum} to {candidates[-1]}: {len(candidates)} possible least primes, '
          f'{len(pooled)} fourth-source rows including replacements {sorted(replacements)}.', flush=True)
    run([binary, work / '47', work / '61', work / '41', work / 'fourth',
         work / '579281', work / 'fourth'], check=True)


def possible_pairs(candidates, primes, large_floors, fixed_exponent=4):
    """Necessary exact upper/lower index bounds after fixing both small primes."""
    high = prod(limit(p) for p in FIXED) * prod(limit(p) for p in large_floors)
    low = prod(index(p, fixed_exponent) for p in FIXED)
    pairs = []
    for x in candidates:
        lower = low * index(x)
        upper = high * limit(x)
        assert lower < TARGET and upper < TARGET
        # If y is feasible then lower*(1+1/y)<target and upper*H(y)>target.
        low_y = lower / (TARGET - lower)
        high_y = TARGET / (TARGET - upper)
        start = bisect_right(primes, max(x, int(low_y)))
        stop = bisect_left(primes, high_y)
        pairs.extend((x, y) for y in primes[start:stop])
    return pairs


def verify_pairs(write_to=None):
    flags = prime_flags(CUTOFF)
    primes = [p for p in range(5, CUTOFF, 6) if flags[p]]
    candidates = [p for p in primes if 1277 <= p <= 3824]
    assert len(candidates) == 163
    lower = prod(index(p) for p in FIXED)
    upper = prod(limit(p) for p in FIXED)
    assert lower * Fraction(1273, 1272) > TARGET
    assert not any(q % 6 == 5 and flags[q] for q in range(1273, 1277))
    assert upper * limit(1277) * limit(CUTOFF)**5 < TARGET  # at least two outsiders below CUTOFF

    low = [p for p in candidates if p < 2549]
    high = [p for p in candidates if p >= 2549]
    assert low[-1] == 2543 and high[:2] == [2549, 2579]
    # In the upper range, even the two least possible outside bases cannot
    # fill the deficit with four others above CUTOFF, and the second is <13000.
    assert upper * limit(2549) * limit(2579) * limit(CUTOFF)**4 < TARGET
    assert upper * limit(2549) * limit(13000)**5 < TARGET
    assert fmpz(579281).is_prime() and (41**5 - 1) // 40 == 5 * 579281
    chars = character_moduli(flags, count=128)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        binary = work / 'pair_check'
        source = Path(__file__).with_name('five_thirds_character_pairs.cpp')
        run(['c++', '-O3', '-std=c++17', str(source), '-o', str(binary)], check=True)
        scanner = work / 'component_factors'
        source = Path(__file__).with_name('five_thirds_component_factors.cpp')
        run(['c++', '-O3', '-std=c++17', str(source), '-o', str(scanner)], check=True)
        # In the lower band we test the case with at least three small
        # outsiders. Its negation, together with the two-outside lower bound
        # above, is exactly the remaining case with two small primes.
        verify_band(low, 2543 * CUTOFF**2, {(1319, 5): 1168751},
                    chars, scanner, binary, work)
        verify_band(high, 3824 * 13000 * CUTOFF, {(2657, 5): 225341},
                    chars, scanner, binary, work)

        # If at most two primes exceed D, four outsiders at most D may
        # be used in the height bound (or fewer at smaller total support).
        large = 10**8
        height = fmpz(1170 * prod(FIXED) * large**4)**2048
        groups = sieved_groups(scanner, large, height, {p: 1277 for p in (*FIXED, 579281)}, chars)
        for p, (rows, smooth) in groups.items():
            assert smooth == ([(5, (579281,))] if p == 41 else [])
            print(f'{p}: {len(rows)} nonsmooth rows above {large}.', flush=True)
        for third in (41, 579281):
            independent_selections(groups[47][0], groups[61][0], groups[third][0], [])

        initial = possible_pairs(candidates, primes, [CUTOFF] * 4)
        published = possible_pairs(candidates, primes, [CUTOFF] * 3 + [large])
        triples = possible_pairs(candidates, primes, [CUTOFF] + [large] * 3)
        assert (len(initial), len(published), len(triples)) == (24650, 15345, 4370)
        assert set(triples) <= set(published) <= set(initial)
        by_least = defaultdict(set)
        for x, y in triples:
            by_least[x].add(y)
        assert len(by_least) == 44

        def compatible(p, factors):
            outside = set(factors) - {5, 13, *FIXED}
            small = {q for q in outside if q <= CUTOFF}
            # Under exactly three primes above large, at most one other
            # prime can lie between CUTOFF and large.
            if len(outside - small) > 1 or len(small) > 2:
                return False
            for x in ([p] if p in by_least else by_least):
                remaining = small - {x}
                if not remaining or (len(remaining) == 1 and remaining <= by_least[x]):
                    return True
            return False

        # If exactly three primes exceed large, x,y and at most one
        # further prime <=large supply the other opening labels.
        openings = max(by_least) * max(y for _, y in triples) * large
        verify_band(sorted(by_least), openings, {}, chars, scanner, binary, work,
                    cutoff=large, accept=compatible)
        four = possible_pairs(candidates, primes, [large] * 4)
        assert len(four) == 729 and max(y for _, y in four) == 539351
        # At 41, the index 5 forces 579281, outside even this new list.
        # At 61, e = 4 mod 6 by sixty_one_exponent_mod_six.
        for p, ell, q in [(41,5,579281),(41,7,43),(47,5,11),(47,7,43),(61,5,131)]:
            assert fmpz(q).is_prime() and (p**ell - 1) // (p-1) % q == 0
            assert q not in {5, 13, *FIXED} and (q < 1277 or max(y for _, y in four) < q <= large)
        final = possible_pairs(candidates, primes, [large] * 4, fixed_exponent=10)
        assert set(final) <= set(four) <= set(triples)
        assert len(final) == 544 and len({x for x, _ in final}) == 22
    print(f'Exactly two outside primes are below four million. '
          f'The index bounds leave {len(initial)} pairs.', flush=True)
    print(f'With the Goto--Ohno largest-prime theorem: {len(published)} pairs. '
          f'Most frequent least primes: {Counter(x for x, _ in published).most_common(3)}.')
    print(f'Three cofactor primes exceed {large}. The index bounds leave {len(triples)} pairs '
          f'with {len({x for x, _ in triples})} distinct least primes.', flush=True)
    print(f'All four remaining primes exceed {large}. Of the {len(four)} remaining pairs, '
          f'{len(final)} survive the exponent-ten bounds, across 22 possible least primes.')
    if write_to:
        write_to.write_text(''.join(f'{x} {y}\n' for x, y in final))
    return final


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--from-least-bound', action='store_true',
                        help='assume the separately replayable bound 1277 <= x <= 3824')
    parser.add_argument('--write-pairs', type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run ordinary Python with assertions enabled.')
    if not args.from_least_bound:
        verify_least_prime_bound()
    verify_pairs(args.write_pairs)
