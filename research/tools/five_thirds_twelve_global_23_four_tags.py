"""Use coprime component sums to test four-large-prime supports at 23.

Assume full twelve-prime support in the two-residue case, with four
cofactor primes exceeding 10^8. The public prime-length verifier supplies
the 787 possible prime indices dividing the component length at 23. If the
reduced components at 23, 61 and x have pairwise coprime products, at least one of the ordinary components at 23,x is a
prime power. Otherwise the two disjoint ordinary supports contribute
at least four distinct primes, with another from the component at 61.
Every surviving single-prime component forces all its stripped small primes.
The five-source character test handles the small supports containing them.
The next ordinary prime x ranges from 401 through 773 here. The companion
five_thirds_twelve_global_23_four.py handles x >= 797. Run this file with
--x 521 for one independently reproducible slice. Python-FLINT and a C++17
compiler are required. The optional gmpy2 accelerates exact power tests.
"""

from argparse import ArgumentParser
from array import array
from bisect import bisect_left
from collections import defaultdict
from functools import cache
from math import gcd, prod
from pathlib import Path
from pickle import load
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_23_conditioned import batches, prepare_components
from five_thirds_twelve_23_prime_candidates import candidates as possible_23_lengths
from five_thirds_twelve_characters import character_moduli
from five_thirds_twelve_fixed import balanced_product, prime_flags
from five_thirds_twelve_global_23_four import D, support_intervals
from five_thirds_twelve_global_29 import verify_four
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_pairs import component_cap
from five_thirds_twelve_remaining_companions import scan


def fits(small, intervals, shorter, primes):
    """Can all additional small factors occur in one permitted support?"""
    if not small:
        return True
    if len(small) > 2:
        return False
    if len(small) == 1 and next(iter(small)) in shorter:
        return True
    for y, a, b in intervals:
        other = small - {y}
        if not other:
            return True
        if len(other) == 1:
            z = next(iter(other))
            i = bisect_left(primes, z, a, b)
            if i < b and primes[i] == z:
                return True
    return False


def reduced(p, ell, small):
    value = (fmpz(p) ** ell - 1) // (p - 1)
    for prime in small:
        assert value % prime == 0
        while value % prime == 0:
            value //= prime
    return value


def tag_rows(x, candidates, intervals, shorter, primes, height, fermat_limit):
    fixed = {5, 13, 23, 61, x}
    tags = set()
    relevant = {}
    for p in (23, 61, x):
        cap = component_cap(height, p)
        retained = {}
        for ell, small, word in candidates[p]:
            if ell > cap or (p == 23 and ell < 31):
                continue
            extra = frozenset(small) - fixed
            if not fits(extra, intervals, shorter, primes):
                continue
            # A nonzero character certifies that the reduced component is
            # neither 1 nor a square. The most significant character is at 3.
            assert word
            retained[ell] = small
            if p == 61 or word.bit_length() < 128:
                continue
            # A single large prime must occur to odd multiplicity: every
            # large prime is 2 mod 3, and the residual is nonsquare.
            if ell <= fermat_limit:
                r = reduced(p, ell, small)
                if not r.is_perfect_power() and pow(fmpz(2), r - 1, r) != 1:
                    continue
            tags.add(extra)
        assert retained
        relevant[p] = retained
    return tags, relevant


# Beyond the short Fermat range these nine components account for the
# widest surviving tagged intervals. Each listed check is performed below.
FERMAT_401 = {(23, n) for n in (2543, 2687, 3307, 3559, 4651, 8287)} | {
    (401, n) for n in (3001, 5011, 5147)
}
# The lemma cofactor_exponents_mod_six in FiveThirdsMordell.lean gives the two residue classes
# for every prime in the cofactor. The loop preserves the entire tail above
# the last listed exponent unless the component-square bound excludes it.
ORDINARY_EXPONENTS = (4, 6, 10, 12, 16, 18, 22, 24, 28, 30, 34, 36, 40)


def sum_mod(base, length, m):
    """Return 1+base+...+base^(length-1) modulo m without division."""
    base %= m
    power, total = fmpz(1), fmpz(0)
    for bit in bin(length)[2:]:
        total = total * (1 + power) % m
        power = power * power % m
        if bit == "1":
            total = (total + power) % m
            power = power * base % m
    return total


def allowed_401_tags(entries, intervals, shorter, primes):
    """Test the hypothetical single prime dividing an odd reduced component."""
    try:
        from gmpy2 import is_power, mpz
    except ImportError:
        # Both libraries test exact proper powers.
        def proper_power(r):
            return r.is_perfect_power()
    else:

        def proper_power(r):
            return is_power(mpz(int(r)))

    fixed = {5, 13, 23, 61, 401}
    least = min(y for y, _, _ in intervals)
    assert all(y >= least for y in shorter)
    flags = prime_flags(50000)
    forbidden = [
        q for q in range(2, len(flags)) if flags[q] and q not in fixed and (q % 3 != 2 or q < least)
    ]
    # An odd prime divisor of sigma(Q^e) either divides e+1 or has
    # multiplicative order at Q dividing gcd(e+1, q-1) and greater than 1.
    moduli = {
        e: prod(fmpz(q) for q in forbidden if (e + 1) % q == 0 or gcd(e + 1, q - 1) > 1)
        for e in ORDINARY_EXPONENTS
    }

    @cache
    def local_height(tag):
        maximum = max((y for y in shorter if tag <= {y}), default=0)
        for y, a, b in intervals:
            other = tag - {y}
            if not other:
                maximum = max(maximum, y * primes[b - 1])
            elif len(other) == 1:
                z = next(iter(other))
                i = bisect_left(primes, z, a, b)
                if i < b and primes[i] == z:
                    maximum = max(maximum, y * z)
        assert maximum
        return fmpz(1170 * 23 * 61 * 401 * maximum) ** 8192

    @cache
    def largest_base(tag, exponent):
        return (local_height(tag) // 18).root(2 * exponent)

    tags = set()
    for p in (23, 401):
        for ell, small, word in entries[p]:
            if word.bit_length() < 128:
                continue
            tag = frozenset(small) - fixed
            assert tag
            q = reduced(p, ell, small)
            if proper_power(q):
                # The unknown prime could be a proper root of this residual.
                tags.add(tag)
                continue
            # If the residual has only one prime factor it must now equal
            # the actual ordinary cofactor prime q (>10^8).
            if ell <= 1100 and pow(fmpz(2), q - 1, q) != 1:
                continue
            if (p, ell) in FERMAT_401:
                assert pow(fmpz(2), q - 1, q) != 1
                continue
            for e in ORDINARY_EXPONENTS:
                # All smaller allowed exponents already have a forbidden
                # output. The component-square bound removes e and larger.
                if q > largest_base(tag, e):
                    break
                # A unit here leaves a possible exponent. Keep the row.
                if sum_mod(q, e + 1, moduli[e]).gcd(moduli[e]) == 1:
                    tags.add(tag)
                    break
            else:
                # There might be an allowed exponent beyond the checked list.
                tags.add(tag)
    return tags


def retained_tuples(x, intervals, shorter, primes, tags):
    for y in shorter:
        assert not any(t.issubset({y}) for t in tags), f"Shorter support at {x},{y}"
    result = set()
    for y, a, b in intervals:
        if any(t.issubset({y}) for t in tags):
            result.update((x, y, z) for z in primes[a:b])
            continue
        for t in tags:
            other = t - {y}
            if len(other) != 1:
                continue
            z = next(iter(other))
            i = bisect_left(primes, z, a, b)
            if i < b and primes[i] == z:
                result.add((x, y, z))
    return result


def union_coprime(slices):
    """A successful union test proves each individual x in this collection."""
    groups = defaultdict(dict)
    for rows in slices:
        for p, choices in rows.items():
            for ell, small in choices.items():
                assert ell not in groups[p] or groups[p][ell] == small
                groups[p][ell] = small

    def value(p):
        return balanced_product(reduced(p, n, s) for n, s in groups[p].items())

    fixed23, fixed61 = value(23), value(61)
    if fixed23.gcd(fixed61) != 1:
        return False
    print("The component products at 23 and 61 are coprime.", flush=True)
    m = fixed23 * fixed61
    del fixed23, fixed61
    all_x = fmpz(1)
    for x in sorted(groups.keys() - {23, 61}):
        all_x = all_x * value(x) % m
    return all_x.gcd(m) == 1


def coprime_groups(slices):
    """Intersect only rows at the same x if unrelated slices share a factor."""
    if not slices:
        return
    if union_coprime(slices):
        print("The other fixed sources are coprime to the 23 and 61 products.", flush=True)
        return
    if len(slices) == 1:
        raise AssertionError(f"Shared large factor at x={max(slices[0])}")
    middle = len(slices) // 2
    coprime_groups(slices[:middle])
    coprime_groups(slices[middle:])


# Each case records the direct-index count, Fermat test limit, and the
# number of complete tuples retained after the single-prime test.
CASES = {
    401: (3763313, 0, 214),
    419: (41022, 1100, 350),
    431: (10062, 1100, 50),
    443: (205818, 1100, 82),
    449: (1238, 1100, 37),
    461: (4485, 1100, 10),
    467: (2308, 1100, 17),
    479: (1325, 1100, 14),
    491: (85634, 1100, 36),
    503: (2945, 1100, 5),
    509: (90, 1100, 1),
    521: (2050387, 500, 93),
    557: (11108, 1100, 6),
    563: (20, 1100, 1),
    569: (132, 1100, 1),
    587: (93, 1100, 93),
    593: (574, 1100, 574),
    599: (953, 1100, 953),
    617: (175, 1100, 2),
    641: (3425, 1100, 4),
    647: (126, 1100, 3),
    653: (24, 1100, 0),
    659: (7, 1100, 0),
    677: (99, 1100, 0),
    683: (135, 1100, 2),
    701: (44, 1100, 0),
    719: (96, 1100, 2),
    743: (12, 1100, 2),
    761: (37, 1100, 37),
    773: (1552, 1100, 3),
}


def compact_rank(scanner, checker, work, by_x, rows23, characters):
    """Strip every possible small support prime, even when it exceeds 100,000."""
    cache = work / "small-prime-components"
    cache.mkdir()
    supports = [row for group in by_x.values() for row in group]
    prepare_components(scanner, cache, supports, characters)
    for x, rows in by_x.items():
        by_y = defaultdict(list)
        for row in rows:
            by_y[row[1]].append(row)
        for ys in batches(sorted(by_y), 8):
            chosen = sorted(row for y in ys for row in by_y[y])
            components = {23: rows23}
            for p in {61, *(q for row in chosen for q in row)}:
                with (cache / str(p)).open("rb") as stream:
                    components[p] = load(stream)
            verify_four(checker, work, chosen, components, least=23)
        print(f"The small-prime label test excludes all {len(rows)} supports at {x}.", flush=True)


def verify(xs=None, *, full_screen=False):
    xs = sorted(CASES) if xs is None else sorted(set(xs))
    if not xs or not set(xs) <= CASES.keys():
        raise ValueError("Choose at least one of the listed first bases.")
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    allowed_23 = set(possible_23_lengths())
    assert (len(allowed_23), min(allowed_23), max(allowed_23)) == (787, 499, 11657)
    flags = prime_flags(D)
    primes = array("I", (p for p in range(401, D, 6) if flags[p]))
    characters = character_moduli(flags, count=128)
    del flags
    assert characters[0][0] == 3
    geometry, allowed_shorter = support_intervals(primes)
    assert {x for x, _, _, _ in geometry if x < 797} == CASES.keys()
    bounds = {}
    for x in xs:
        intervals = [(y, a, b) for u, y, a, b in geometry if u == x]
        shorter = {y for u, y in allowed_shorter if u == x}
        maximum = max([y * primes[b - 1] for y, a, b in intervals] + list(shorter))
        bounds[x] = intervals, shorter, fmpz(1170 * 23 * 61 * x * maximum) ** 8192
    with TemporaryDirectory() as temp:
        work = Path(temp)
        scanner = compile_tool(work, "five_thirds_component_factors")
        checker = compile_tool(work, "five_thirds_five_character_pairs")
        cap = max(h for _, _, h in bounds.values())
        candidates = scan(scanner, {23, 61, *xs}, D, cap, characters, minimum=23, excluded=(41, 47))
        candidates[23] = [entry for entry in candidates[23] if entry[0] in allowed_23]
        slices = []
        triples = {}
        for x in xs:
            intervals, shorter, height = bounds[x]
            original_count, fermat_limit, expected_count = CASES[x]
            assert sum(b - a for _, a, b in intervals) == original_count
            tags, rows = tag_rows(x, candidates, intervals, shorter, primes, height, fermat_limit)
            if x == 401:
                entries = {
                    p: [entry for entry in candidates[p] if entry[0] in rows[p]] for p in (23, 401)
                }
                tags = allowed_401_tags(entries, intervals, shorter, primes)
            if frozenset() not in tags:
                slices.append(rows)
            # An empty tag keeps every full tuple, so no coprimality is
            # needed for that x. Shorter supports are checked above.
            survivors = retained_tuples(x, intervals, shorter, primes, tags)
            assert len(survivors) == expected_count
            print(
                f"At {x}, {len(survivors)} of {sum(b - a for _, a, b in intervals)} "
                f"complete triples require the five-source test.",
                flush=True,
            )
            triples[x] = sorted(survivors)
        coprime_groups(slices)
        # These three cases also passed the complete scan through their largest
        # small labels. The restricted sieve tests all labels that can be actual
        # divisors and admits any additional row until the character test.
        compact = {} if full_screen else {x: triples.pop(x) for x in (419, 443, 491) if x in triples}
        if compact:
            compact_rank(scanner, checker, work, compact, candidates[23], characters)
        for x, survivors in triples.items():
            if not survivors:
                continue
            height = fmpz(1170 * 23 * 61 * max(map(prod, survivors))) ** 8192
            outside = {p for _, y, z in survivors for p in (y, z)}
            # The three fixed roles have already been scanned through D. For
            # the two variable roles it suffices to strip through the largest
            # possible small prime in this collection of complete supports.
            cutoff = max(max(outside), max(component_cap(height, p) for p in outside) + 1)
            raw = scan(scanner, outside, cutoff, height, characters, minimum=23, excluded=(41, 47))
            raw.update({p: candidates[p] for p in (23, 61, x)})
            caps = {p: component_cap(height, p) for p in raw}
            usable = {
                p: [
                    (n, s, w)
                    for n, s, w in entries
                    if n <= caps[p] and all(q in {5, 13, 23, 61} or q >= 401 for q in s)
                ]
                for p, entries in raw.items()
            }
            verify_four(checker, work, survivors, usable, least=23)
    print(f"Excluded the specified four-large cases at {sorted(xs)}.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, nargs="+", choices=sorted(CASES), default=sorted(CASES))
    parser.add_argument(
        "--full-screen",
        action="store_true",
        help="scan every prime through the largest small label also for 419, 443 and 491",
    )
    args = parser.parse_args()
    verify(args.x, full_screen=args.full_screen)
