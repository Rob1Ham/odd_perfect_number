"""Exclude a twelve-prime two-residue witness containing 41, 47 and 2063.

Requires ordinary Python with python-flint. Run this file for both the
five-base prerequisite and the four-base calculation. --four-only replays
the four-base step under the additional hypothesis that 3329 is absent.
"""

from argparse import ArgumentParser
from fractions import Fraction
from math import prod

from flint import fmpz

from five_thirds_twelve_fixed import main as verify_five_bases, prime_flags


FIXED = (41, 47, 61, 2063)
CAPS = {41: 28300, 47: 27296, 61: 25565, 2063: 13770, 579281: 7920}
CUTOFF = 4_000_000


def opening_bounds():
    target = Fraction(65, 61)
    def limit(p):
        return Fraction(p, p - 1)
    lower = prod(Fraction((p**5 - 1) // (p - 1), p**4) for p in FIXED)
    assert lower * Fraction(3328, 3327) > target
    # 3329 is handled separately. All other outside primes are 5 mod 6.
    assert not any(fmpz(q).is_prime() and q % 6 == 5
                   for q in range(3328, 3347) if q != 3329)
    upper = prod(limit(p) for p in FIXED)
    assert upper * limit(17000)**5 < target
    assert upper * limit(3347) * limit(CUTOFF)**4 < target
    # At least two further distinct primes are needed, the first below
    # 17000 and the second below CUTOFF. Hence at most three exceed CUTOFF.
    scale = 18 * 65
    height = fmpz(scale * prod(FIXED) * 17000 * CUTOFF) ** (2 ** (18 - 6))
    for p, cap in CAPS.items():
        assert 18 * fmpz(p) ** (2 * cap) > height


def small_prime_factors(p, ell, flags, progression=None):
    factors = [ell] if (p - 1) % ell == 0 else []
    candidates = (q for q in range(2 * ell + 1, len(flags), 2 * ell) if flags[q]) if progression is None else progression(ell)
    for q in candidates:
        if (p - 1) % q and pow(p, ell, q) == 1:
            factors.append(q)
    return factors


def component_signatures(p, cap, fixed, minimum, slots, flags, characters, progression=None):
    components = ((ell, small_prime_factors(p, ell, flags, progression))
                  for ell in range(5, cap + 1) if flags[ell])
    return character_rows(p, components, fixed, minimum, slots, characters)


def character_rows(p, components, fixed, minimum, slots, characters):
    allowed = {5, 13, *fixed}
    moduli_product = prod(q for q, _ in characters)
    result = []
    smooth = []
    for ell, small in components:
        outside = [q for q in small if q not in allowed]
        if any(q < minimum or q % 3 == 1 for q in outside) or len(outside) > slots:
            continue
        remainder = (fmpz(p) ** ell - 1) // (p - 1)
        for q in small:
            assert remainder % q == 0
            while remainder % q == 0:
                remainder //= q
        if remainder == 1:
            smooth.append((ell, tuple(outside)))
            continue
        value = int(remainder % moduli_product)
        bits = 0
        for q, squares in characters:
            assert value % q
            bits = 2 * bits + (value % q not in squares)
        assert bits, f'Zero character vector at base {p}, index {ell}.'
        result.append(bits)
    return result, smooth


def signatures(p, cap, fixed, minimum, slots, flags, characters):
    result, smooth = component_signatures(p, cap, fixed, minimum, slots, flags, characters)
    assert smooth == ([(5, (579281,))] if p == 41 else [])
    print(f'{p}: {len(result)} nontrivial remainder rows, smooth rows {smooth}.', flush=True)
    return result


def independent_selections(first, second, third, fourth):
    """No nonempty subset of a four-row selection can have XOR zero."""
    a, b, c, d = ([0, *group] for group in (first, second, third, fourth))
    # Omitting a group contributes zero. A nonempty pair with value zero
    # must be caught even though the empty pair has that value as well.
    assert set(first).isdisjoint(second) and set(third).isdisjoint(fourth)
    block_size = max(1, 700000 // len(b))
    for start in range(0, len(a), block_size):
        left = {x ^ y for x in a[start:start + block_size] for y in b}
        left.discard(0)
        for x in c:
            assert all((x ^ y) not in left for y in d), 'A nonempty subset has zero character vector.'
    print(f'Only the empty selection matches across {len(a) * len(b)} and '
          f'{len(c) * len(d)} pairs.', flush=True)


def character_moduli(flags, count=48):
    # The last 48 of the first 128 odd primes suffice. Each bit is
    # multiplicative in the sense that products XOR the two input bits.
    odd_primes = [q for q in range(3, 1000, 2) if flags[q]][:128]
    assert len(odd_primes) == 128
    return [(q, {a * a % q for a in range(1, q)}) for q in odd_primes[-count:]]


def verify_four_bases():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    opening_bounds()
    flags = prime_flags(CUTOFF)
    characters = character_moduli(flags)
    rows = {p: signatures(p, cap, FIXED, 3347, 5, flags, characters) for p, cap in CAPS.items()}
    assert fmpz(579281).is_prime() and (41**5 - 1) // 40 == 5 * 579281
    for fourth in (41, 579281):
        independent_selections(rows[47], rows[61], rows[2063], rows[fourth])
    print('Four independent character vectors require four primes above four million; '
          'at most three can occur.')


def verify_least_prime_bound():
    """Without 2063, these three fixed primes force another below 3825."""
    fixed = (41, 47, 61)
    limit = lambda p: Fraction(p, p - 1)
    assert prod(limit(p) for p in fixed) * limit(3825)**3 * limit(CUTOFF)**3 < Fraction(65, 61)
    # If every outside prime is >=3825, at least four more are below
    # CUTOFF. At most two prime divisors of the cofactor can then exceed it.
    height = fmpz(1170 * prod(fixed) * CUTOFF**4) ** (2 ** (18 - 7))
    caps = {41: 21935, 47: 21157, 61: 19815, 579281: 6139}
    flags = prime_flags(CUTOFF)
    characters = character_moduli(flags)
    rows = {}
    for p, cap in caps.items():
        assert 18 * fmpz(p)**(2 * cap) > height
        rows[p] = signatures(p, cap, fixed, 3825, 6, flags, characters)
    for third in (41, 579281):
        independent_selections(rows[47], rows[61], rows[third], [])
    print('The cofactor with 41 and 47 requires an additional prime below 3825.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--four-only', action='store_true',
                        help='assume the separately checked exclusion when 3329 also divides the cofactor')
    args = parser.parse_args()
    if not args.four_only:
        verify_five_bases()
    verify_four_bases()
    verify_least_prime_bound()
