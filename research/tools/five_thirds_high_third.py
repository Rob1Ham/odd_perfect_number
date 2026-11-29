"""Check the third-largest-prime exclusion in the nine-residual-prime case.

The nine-prime proof supplies x < 2*10**14, y < 2*10**31, P > 10**151,
and a nontrivial order of P modulo 131 dividing its length. The research note
proves the valuation and primitive-divisor implications used below.
"""

from itertools import product
from math import prod

from five_thirds_fourth_support import (
    FORCED, R, TARGET, abundancy, interval_survivors, is_prime, limiting_index, sigma_power,
)
from five_thirds_nine_support import least_nontrivial_root


FIRST = (29, 251, 5231, 5792789)
SECOND = (29, 251, 5231, 5792807)
REMAINING = (29, 251, 5237, 2553041)
SHORT_LENGTHS = {
    29: {3: 67, 5: 732541, 7: 7, 11: 23, 13: 521, 17: 3911, 19: 1386659,
         23: 131327761273, 29: 59, 31: 36767},
    5792789: {3: 7, 5: 35201, 7: 17599, 11: 23, 13: 599, 17: 17239, 19: 419, 23: 1289},
    5792807: {3: 19, 5: 11, 7: 4019, 11: 23, 13: 53, 17: 307, 19: 9349, 23: 44851},
}


def check_exponent_floor(p, floor, u, outputs):
    witnesses = SHORT_LENGTHS[p]
    for ell, q in witnesses.items():
        assert is_prime(ell) and is_prime(q)
        assert sigma_power(p, ell - 1) % q == 0
        # The remaining three residual primes are above u and equal 2 modulo 3.
        assert q not in outputs and (q < u or q % 3 == 1)
    assert all(any(length % ell == 0 for ell in witnesses)
               for length in range(3, floor + 1, 2))


def capacity_without_largest(base_caps, fixed_suppliers=0):
    """Each fixed supplier is non-one with base weight one."""
    caps = []
    for one_x, one_y, one_P in product((False, True), repeat=3):
        j = one_x + one_y + one_P
        free_cap = sum(j - 1 if one else base_cap + j
                       for one, base_cap in zip((one_x, one_y), base_caps))
        caps.append(fixed_suppliers * (1 + j) + free_cap)
    return max(caps)


def check_prefix(prefix, odd_factors, small_suppliers, root_minimum, u_cap):
    u = prefix[-1]
    fixed = (*FORCED, *prefix)
    outputs = (13, 61, *fixed)
    assert len(set(outputs)) == 8 and all(is_prime(q) for q in outputs)
    for s in (29, u):
        assert all(q % s != 1 for q in outputs)
    check_exponent_floor(29, 36, u, outputs)
    check_exponent_floor(u, 28, u, outputs)

    assert all(pow(p, 7, 29) != 1 for p in fixed if p != 29)
    x_root = least_nontrivial_root(11, 29)
    y_root = least_nontrivial_root(22, 29)
    assert 2 * 10**14 < x_root == 732369575995099
    assert 2 * 10**31 < y_root == 48292266116286025880113095883420
    assert capacity_without_largest((10, 21)) == 33 < 36

    h = prod(odd_factors)
    assert (u - 1) % h == 0 and ((u - 1) // h).bit_count() == 1
    assert {p for p in fixed if p != u and pow(p, h, u) == 1} == small_suppliers
    assert all(pow(p, h, u**2) != 1 for p in small_suppliers)
    assert 2 * 10**31 < least_nontrivial_root(6, u) == root_minimum
    assert capacity_without_largest((5, 5), len(small_suppliers)) == u_cap < 28

    assert 29 - 1 == 4 * 7 and 131 - 1 == 2 * 5 * 13
    for a, b, c in product((7, 29), (5, 13), (*odd_factors, u)):
        assert len({a, b, c}) == 3 and all(is_prime(p) for p in (a, b, c))
        orders = (a * c, b * c, a * b * c)
        assert len(set(orders)) == 3
        assert all((q - 1) % order for q in outputs for order in orders)


def check_third_largest():
    cutoff = 3 * 10**12
    assert limiting_index(2 * cutoff)**2 * limiting_index(10**151) < limiting_index(cutoff)
    assert interval_survivors(4, cutoff=cutoff) == {FIRST}


def check_next_interval():
    cutoff = 10**12
    assert limiting_index(2 * cutoff)**2 * limiting_index(10**151) < limiting_index(cutoff)
    candidates = interval_survivors(4, cutoff=cutoff)
    assert len(candidates) == 7
    possible = set()
    for prefix in candidates:
        assert prefix[0] == 29
        for length, q in ((5, 732541), (7, 7)):
            assert q < 2 * cutoff and q not in (13, 61, *FORCED, *prefix)
            assert is_prime(q) and sigma_power(29, length - 1) % q == 0
        # Length divisible by three was excluded earlier. This leaves e_29 >= 10.
        lower = abundancy(131, 36) * abundancy(R, 52) * abundancy(29, 10)
        lower *= prod(abundancy(p, 4) for p in prefix[1:])
        if lower < TARGET:
            possible.add(prefix)
    assert possible == {FIRST, SECOND, REMAINING}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    check_prefix(FIRST, (43, 33679), {131, 5231}, 4496753635237186086939022131170222, 16)
    check_prefix(SECOND, (2896403,), {29, 131, 251, 5231}, 14395605463411600035130986655672024, 20)
    print("Excluded both four-prime lists ending in 5792789 and 5792807.")
    check_third_largest()
    print("With nine residual primes in the exact-four case, the third-largest is below 6*10^12.")
    check_next_interval()
    print("If the third-largest reaches 2*10^12, the four smaller free primes must be", REMAINING)
