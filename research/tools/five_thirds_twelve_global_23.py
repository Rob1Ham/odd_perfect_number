"""Necessary support conditions when 23 divides d and 5d has at most twelve distinct primes.

In the two-residue family, the cofactor v satisfies 61 sigma(v) = 65v and has
at most nine prime divisors. The exponent floors at 23,61 are 30,106 and all
other primes are at least 401 and congruent to 5 modulo 6. All prime divisors
of the length at 23 are at least 31 by TwentyThreeExponent.witness_exponents.

Run with python-flint and a C++17 compiler. The full replay checks quadratic
characters and exact GCDs of products with hundreds of millions of bits.
Use --index-only for the support projections. Three- and four-large projections
stop after the first two additional small primes and may include infeasible pairs.
"""

from argparse import ArgumentParser
from bisect import bisect_right
from functools import lru_cache
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import balanced_product, prime_flags
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_rank_five import quadratic_signature, reduced_residue
from five_thirds_twelve_pairs import TARGET, component_cap, index, limit
from five_thirds_twelve_remaining_companions import scan


D = 10**8
FIXED = {5, 13, 23, 61}
LOW = index(23, 30) * index(61, 106)
HIGH = limit(23) * limit(61)
I4 = lru_cache(None)(index)
H = lru_cache(None)(limit)
FIVE_PAIRS = {(401, 28211), (401, 28229), (419, 7001), (443, 3671)}
FACTORS = {
    31: (40888990028603, 1817748739889319695512796411),
    37: (1925658337781, 5713839242138307627889538424597962861),
}


def ordinary(start, end):
    return [p for p in range(start + (5 - start) % 6, end + 1, 6) if fmpz(p).is_prime()]


def next_candidates(large, cutoff=D):
    """The least additional prime lies among these if there are 'large' reserved primes."""
    upper = HIGH * H(cutoff)**large
    slots = 7 - large
    assert slots >= 1 and upper < TARGET
    # Bernoulli gives H(x)^slots <= x/(x-slots) when x>slots.
    bound = int(slots * TARGET / (TARGET - upper))
    primes = ordinary(401, bound + 500)
    assert sum(p > bound for p in primes) >= slots
    candidates = []
    for i, p in enumerate(primes):
        if upper * prod(H(q) for q in primes[i:i+slots]) <= TARGET:
            break
        assert p <= bound
        candidates.append(p)
    return candidates


def project_pairs(large):
    """Test the lower interval and the largest possible upper interval at each pair."""
    upper = HIGH * H(D)**large
    slots = 7 - large
    xs = next_candidates(large)
    assert slots >= 2 and upper * H(401) < TARGET
    # Every candidate needs at least two more smalls. Larger x only shrinks
    # the endpoint for y. List enough extra primes to bound the open slots.
    bound = int((slots - 1) * TARGET / (TARGET - upper * H(401)))
    primes = ordinary(401, bound + 500)
    assert sum(p > bound for p in primes) >= slots
    pairs = set()
    for x in xs:
        first_high = upper * H(x)
        first_low = LOW * I4(x)
        start = bisect_right(primes, x)
        for i in range(start, len(primes)):
            y = primes[i]
            if first_high * prod(H(p) for p in primes[i:i+slots-1]) <= TARGET:
                break
            assert y <= bound and y < D
            if first_low * I4(y) <= TARGET:
                pairs.add((x, y))
    return pairs


def has_one_more(x, y, upper):
    """Check existence of a possible last prime <=D without listing all such primes."""
    hi = upper * H(x) * H(y)
    lo = LOW * I4(x) * I4(y)
    if lo >= TARGET:
        return False
    stop = min(D, int(TARGET/(TARGET-hi))) if hi < TARGET else D
    # I(p,4)>1+1/p. Both I(p,4) and H(p) decrease in p.
    start = max(y + 1, int(lo/(TARGET-lo)) + 1)
    for p in range(start + (5-start) % 6, stop+1, 6):
        if hi * H(p) <= TARGET:
            return False
        if lo * I4(p) <= TARGET and fmpz(p).is_prime():
            return True
    return False


def inventory():
    assert HIGH * H(401) * H(D)**6 < TARGET
    five = project_pairs(5)
    assert five == FIVE_PAIRS
    four = project_pairs(4)
    upper4 = HIGH * H(D)**4
    no_third = {xy for xy in four if upper4 * prod(H(p) for p in xy) > TARGET}
    four = {xy for xy in four if xy in no_third or has_one_more(*xy, upper4)}
    three = project_pairs(3)
    assert (len(three), len(four)) == (11451, 2275)
    assert no_third == FIVE_PAIRS
    print(f'Three reserved above {D}: {len(three)} projected pairs, '
          f'{len(set(x for x, _ in three))} first primes; the last two slots use an upper bound.')
    print(f'Four reserved: {len(four)} possible pairs after testing the optional last slot, '
          f'{len(set(x for x, _ in four))} first primes; optional prefixes {sorted(no_third)}.')
    print(f'Five reserved: {sorted(five)}. Six are impossible.', flush=True)

    caps = {}
    for xy in sorted(five):
        upper = HIGH * prod(H(p) for p in xy)
        left, right = D, 10**9
        assert upper * H(left)**5 > TARGET > upper * H(right)**5
        while right-left > 1:
            mid = (left+right)//2
            if upper * H(mid)**5 > TARGET:
                left = mid
            else:
                right = mid
        caps[xy] = left
    assert max(caps.values()) == 728528146
    print(f'Upper bounds on the fifth-largest prime: {caps}.')

    for ell, pair in FACTORS.items():
        assert all(q % 6 == 5 and fmpz(q).is_prime() for q in pair)
        assert prod(pair) == (23**ell-1)//22
    assert len({q for pair in FACTORS.values() for q in pair}) == 4
    largest_pair = HIGH * H(401) * H(28229)
    assert all(largest_pair * prod(H(q) for q in pair) * H(D)**3 < TARGET
               for pair in FACTORS.values())
    both = prod(H(q) for pair in FACTORS.values() for q in pair)
    assert {xy for xy in five if HIGH * prod(H(p) for p in xy) * both * H(D) > TARGET} == {(419, 7001)}
    return next_candidates(2), caps


def rank_height(xs):
    # Keep t-1 or t-2 small opening labels when v has t<=9 primes. In the
    # latter case keep 23,61,x and at most four more small labels. Fewer
    # labels at smaller t leave at most the indicated number of doublings.
    return max(fmpz(1170 * 23 * 61 * D**6)**1024,
               fmpz(1170 * 23 * 61 * max(xs) * D**4)**2048)


def scan_initial(scanner, xs, height, characters):
    # A varying source really can have 23 as an output. Feed 23 as the sieve
    # floor and remove the forbidden gap (23,401) when selecting its rows.
    return scan(scanner, {23, 61, *xs}, D, height, characters, minimum=23, excluded=(41, 47))


def force_three(scanner, xs, height, characters, raw):
    def choices(p, least):
        return [(n, small, vector) for n, small, vector in raw[p]
                if (p != 23 or n >= 31)
                and all(q in FIXED or (q >= least and q % 6 == 5) for q in small)]

    fixed = []
    for p in (61, 23):
        rows = choices(p, 401)
        assert rows and all(vector for _, _, vector in rows)
        fixed.append({v for _, _, v in rows})
    assert fixed[0].isdisjoint(fixed[1])
    pooled = set()
    smooth = []
    for x in xs:
        for n, small, vector in choices(x, x):
            if vector:
                pooled.add(vector)
            else:
                alt = max(set(small) - FIXED - {x})
                assert alt > x and fmpz(alt).is_prime() and ((x**n-1)//(x-1)) % alt == 0
                smooth.append((x, n, alt))
    missing = {alt for _, _, alt in smooth if alt not in raw}
    if missing:
        raw.update(scan(scanner, missing, D, height, characters, minimum=23, excluded=(41, 47)))
    for x, _, alt in smooth:
        rows = choices(alt, x)
        assert rows and all(v for _, _, v in rows)
        pooled.update(v for _, _, v in rows)
    independent_selections(*fixed, pooled, [])
    print(f'At most two primes above {D} contradict the rank of actual residuals. '
          f'{len(xs)} possible first small primes; smooth replacements {smooth}.', flush=True)


def medium_factors(p, ell, upper):
    # For a new permissible factor q>D, the order of p modulo q is ell,
    # so q=2*ell*k+1 and ell*k=2 mod 3. Testing composites as well cannot
    # omit a prime. Only exact prime divisors are stripped.
    k = (D - 1)//(2*ell) + 1
    k += (2*ell - k) % 3
    first = 2*ell*k+1
    return [q for q in range(first, upper+1, 6*ell)
            if pow(p, ell, q) == 1 and fmpz(q).is_prime()]


def exclude_close_pair(raw, height, characters):
    x, y = 401, 28229
    bound = 350000000
    assert HIGH * H(x) * H(y) * H(D)**3 * H(bound)**2 < TARGET
    # At most one prime can exceed bound, so the two fixed sources' lengths
    # lie inside the ranges already scanned, using the other eight openings.
    local_height = fmpz(1170 * 23 * 61 * x * y * bound**4)**1024
    assert local_height <= height
    modulus = prod(q for q, _ in characters)
    groups = []
    for p in (61, 23):
        vectors = set()
        for ell, small, _ in raw[p]:
            if (p == 23 and ell < 31) or not set(small) <= FIXED | {x, y}:
                continue
            extra = medium_factors(p, ell, bound)
            residue = reduced_residue(p, ell, (*small, *extra), modulus)
            vectors.add(quadratic_signature(residue, characters))
        assert vectors
        groups.append(vectors)
    assert groups[0].isdisjoint(groups[1])
    print(f'Five above {D} with pair {(x,y)} require at most one prime above {bound}; '
          f'two independent stripped components exclude this pair.', flush=True)


def check_coprime_to_rows(value, leaves):
    """Reduce modulo a balanced product tree, then check each exact leaf GCD."""
    levels = [leaves]
    while len(levels[-1]) > 1:
        row = levels[-1]
        parents = [a*b for a, b in zip(row[::2], row[1::2])]
        if len(row) % 2:
            parents.append(row[-1])
        levels.append(parents)
    remainders = [value % levels.pop()[0]]
    while levels:
        row = levels.pop()
        remainders = [remainders[i//2] % m for i, m in enumerate(row)]
    assert len(leaves) == len(remainders)
    assert all(m.gcd(r) == 1 for m, r in zip(leaves, remainders))


def five_large_products(scanner, x, y, fifth_bound):
    """Three pairwise coprime ordinary residuals with even nonsquare values force six primes."""
    # A fifth cofactor opening is provided by the least of five large
    # primes. Its exact upper bound was obtained from this pair's deficit.
    # With nine primes, at most 18-5=13 further height doublings remain.
    height = fmpz(1170 * 23 * 61 * x * y * fifth_bound)**8192
    bases = (23, x, y)
    args = [str(scanner), str(D)]
    for p in bases:
        args.extend(map(str, (p, component_cap(height, p), 23)))
    rows = {p: [] for p in bases}
    for line in run(args, check=True, capture_output=True, text=True).stdout.splitlines():
        p, ell, *small = map(int, line.split())
        if (p == 23 and ell < 31) or not set(small) <= FIXED | {x, y}:
            continue
        rows[p].append((ell, small))

    residuals = {}
    for p in bases:
        values = []
        for ell, small in rows[p]:
            remainder = (fmpz(p)**ell - 1) // (p-1)
            for q in small:
                assert remainder % q == 0
                while remainder % q == 0:
                    remainder //= q
            # All permissible large primes are 2 modulo 3. A power of a
            # single such prime is either 2 modulo 3 or a perfect square.
            assert remainder % 3 == 1 and not remainder.is_square(), (p, ell, small)
            values.append(remainder)
        assert values
        residuals[p] = values
    print(f'{x},{y}: admissible row counts {[len(residuals[p]) for p in bases]}.', flush=True)
    at_23 = balanced_product(residuals.pop(23))
    at_x = balanced_product(residuals[x])
    check_coprime_to_rows(at_23 * at_x, residuals.pop(y))
    check_coprime_to_rows(at_23, residuals.pop(x))
    print(f'{x},{y}: three disjoint residuals each require two primes above {D}.', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--index-only', action='store_true')
    args = parser.parse_args()
    xs, caps = inventory()
    assert len(xs) == 110 and (xs[0], xs[-1]) == (401, 1931)
    if not args.index_only:
        with TemporaryDirectory() as tmp:
            scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
            chars = character_moduli(prime_flags(1000), count=128)
            height = rank_height(xs)
            raw = scan_initial(scanner, xs, height, chars)
            force_three(scanner, xs, height, chars, raw)
            exclude_close_pair(raw, height, chars)
            for xy in sorted(FIVE_PAIRS - {(401, 28229)}):
                five_large_products(scanner, *xy, caps[xy])
            print(f'If 23 divides a two-residue witness d and 5d has at most twelve distinct primes, '
                  f'exactly three or four cofactor primes exceed {D}.')


if __name__ == '__main__':
    main()
