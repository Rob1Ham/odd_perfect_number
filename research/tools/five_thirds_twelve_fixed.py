"""Check the twelve-prime obstruction from shared factors of three component sums.

Run with ordinary Python and python-flint. The input is a positive 65/61
cofactor with at most nine distinct prime divisors, only 61 congruent to one
modulo three, and the five fixed primes below. The other primes and every
exponent are unrestricted. See FiveThirdsTwelveFixedHeight for the bound.
"""

from fractions import Fraction
from itertools import combinations
from math import isqrt, prod

from flint import fmpz


FIXED = (61, 41, 47, 2063, 3329)
BASES = (47, 2063, 3329)
LENGTH_CAPS = (36684, 18507, 17415)
CUTOFF = 10**6
SHARED_FACTORS = {10567: 1838659, 12763: 3982057}


def prime_flags(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p * p::p] = bytes((bound - p * p) // p + 1)
    return flags


def verify_bounds():
    # Every cofactor exponent is at least four. A further base q contributes
    # at least 1+1/q to the cofactor index.
    lower = prod(Fraction((p**5 - 1) // (p - 1), p**4) for p in FIXED)
    assert lower * Fraction(CUTOFF + 1, CUTOFF) > Fraction(65, 61)

    # Two labels per cofactor prime, five openings in the ordered height
    # argument. Also 18*p^(2e) <= 1170*v for the actual exponent e.
    scale = 18 * 65
    height = fmpz(scale * prod(FIXED)) ** (2 ** (18 - len(FIXED)))
    for p, cap in zip(BASES, LENGTH_CAPS):
        assert 18 * fmpz(p) ** (2 * cap) > height


def has_forbidden_factor(p, ell, fixed, floor, flags):
    # A prime divisor of Phi_ell(p) either equals ell and divides p-1,
    # or has multiplicative order ell and is 1 modulo 2*ell.
    def forbidden(q):
        return q not in fixed and (q <= floor or q % 3 == 1)

    if (p - 1) % ell == 0 and forbidden(ell):
        return True
    for q in range(2 * ell + 1, len(flags), 2 * ell):
        if flags[q] and forbidden(q) and (p - 1) % q and pow(p, ell, q) == 1:
            return True
    return False


def component_rows(p, cap, fixed, floor, flags):
    rows = {}
    for ell in range(5, cap + 1):
        if not flags[ell] or has_forbidden_factor(p, ell, fixed, floor, flags):
            continue
        remainder = (fmpz(p) ** ell - 1) // (p - 1)
        for q in fixed:
            while remainder % q == 0:
                remainder //= q
        rows[ell] = remainder
    return rows


def balanced_product(values):
    level = list(values)
    while len(level) > 1:
        pairs = [a * b for a, b in zip(level[::2], level[1::2])]
        if len(level) % 2:
            pairs.append(level[-1])
        level = pairs
    return level[0] if level else fmpz(1)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    verify_bounds()
    allowed = {5, 13, *FIXED}
    flags = prime_flags(CUTOFF)
    products = {}
    required = 0
    for p, cap in zip(BASES, LENGTH_CAPS):
        # Every positive admissible exponent length has a prime divisor >=5.
        rows = component_rows(p, cap, allowed, CUTOFF, flags)
        if p in (2063, 3329):
            # These two actual cross-component divisors are both forbidden.
            # Verify the witnesses before removing their indices.
            for ell, q in SHARED_FACTORS.items():
                assert fmpz(q).is_prime() and q % 3 == 1 and q not in allowed
                assert ell in rows and rows[ell] % q == 0
                del rows[ell]
        assert rows and all(r > 1 for r in rows.values())
        # If a remainder is 1 mod 3 and nonsquare, at least two distinct
        # outside primes occur: every possible outside prime is 2 mod 3.
        weak = [ell for ell, r in rows.items() if r % 3 != 1 or r.is_square()]
        count = 1 if weak else 2
        print(f'{p}: {len(rows)} prime indices, at least {count} outside primes; '
              f'indices missing the two-prime test {weak}.', flush=True)
        products[p] = balanced_product(rows.values())
        required += count
    for p, q in combinations(BASES, 2):
        common = products[p].gcd(products[q])
        assert common == 1, f'The component groups at {p} and {q} share a factor.'
        print(f'Component products at {p} and {q} are coprime.', flush=True)
    available = 9 - len(FIXED)
    assert required > available
    print(f'The chosen components require at least {required} outside primes; '
          f'the cofactor has room for {available}.')

    # Positive collision control outside the proven length bounds.
    ell, q = 500037341, 1000074683
    assert fmpz(ell).is_prime() and fmpz(q).is_prime() and q == 2 * ell + 1
    assert all(p % q != 1 and pow(p, ell, q) == 1 for p in FIXED)
    print(f'At length {ell}, prime {q} divides all five component sums.')


if __name__ == '__main__':
    main()
