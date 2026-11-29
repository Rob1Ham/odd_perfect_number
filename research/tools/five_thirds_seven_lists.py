"""Exclude the seven half-trillion lists for the exact-four, nine-prime branch.

Run after five_thirds_rational_gap.py. Its uniform upper bound on the
third-largest prime and the earlier bounds on y and P are inputs here.
"""

from fractions import Fraction
from math import ceil, floor, gcd, isqrt, prod

from five_thirds_rational_gap import (
    FORCED, HALF_TRILLION_LISTS, LARGEST_INDEX_BOUND, R, TARGET, WITNESSES,
    abundancy, check_gap, is_prime, large_y_intervals, limiting_index, sigma_power, verify_floor,
)


# Each row specifies the last three listed bases, a lower bound X for x,
# the split Y for y, and the number of closed intervals tested above Y.
ROWS = (
    (251, 5231, 5792861, 46 * 10**10, 5 * 10**18, 14334),
    (251, 5231, 5792867, 42 * 10**10, 10**20, 610),
    (251, 5231, 5792879, 37 * 10**10, 19 * 10**17, 24188),
    (251, 5231, 5792909, 27 * 10**10, 4 * 10**17, 64764),
    (251, 5237, 2553053, 41 * 10**10, 7 * 10**18, 8268),
    (359, 719, 456737, 31 * 10**10, 10**22, 4),
    (467, 491, 980417, 51 * 10**10, 3 * 10**20, 326),
)
EXTRA_WITNESSES = {
    359: {3: 7, 5: 16656709681, 7: 211, 11: 67, 13: 937, 19: 305597, 23: 461},
    467: {**WITNESSES[467], 23: 1151},
    491: {**WITNESSES[491], 19: 2129, 23: 47},
    719: {3: 487, 5: 11, 7: 4159, 11: 23, 13: 79, 17: 137, 19: 1492261},
    5231: {3: 7, 5: 5, 7: 71, 11: 4643, 17: 103},
    5471: {3: 7, 5: 5, 7: 337, 13: 313},
    5792861: {3: 7, 5: 5, 7: 743},
    5792867: {3: 43, 5: 11, 7: 71},
    5792879: {3: 19, 5: 11, 7: 7},
    5792909: {3: 57271, 5: 1481, 7: 43},
    5792933: {3: 31, 5: 11, 7: 43},
    2553053: {3: 181, 5: 1721, 7: 11047},
    456737: {3: 97, 7: 7},
    116819: {3: 19, 5: 41, 7: 14533},
}


def check_x_lower(fixed, x_lower):
    initial = prod(abundancy(p, e) for p, e in zip(fixed, (36, 52, 4, 4, 4, 4)))
    assert initial * (1 + Fraction(1, 10**7)) > TARGET
    verify_floor(29, 36, fixed, 10**7)
    _, _, _, b, _, _ = fixed
    if b == 251:
        assert sigma_power(b, 4) % 5 == 0
    revised = (36, 52, 36, 6 if b == 251 else 4, 4, 4)
    lower = prod(abundancy(p, e) for p, e in zip(fixed, revised))
    assert lower * (1 + Fraction(1, x_lower)) > TARGET


def only_free_primes(block, fixed):
    """After this check the only possible prime factors of the block are x,y."""
    assert 1 < block < 10**151 and gcd(block, prod((*fixed, 13, 61))) == 1


def check_length_at_5231(fixed, x_lower):
    block = sigma_power(5231, 12)
    only_free_primes(block, fixed)
    q = 40165725956981
    assert is_prime(q) and q > 10**12 and block % q == 0  # q must equal y.
    rest = block // q
    assert rest % q and rest % 3 == 2 and 10**12 < rest < x_lower**3
    # The cofactor would be x to an odd exponent, too large for x and too small for x^3.


def check_exception(p, ratio, floors, x_lower):
    ell = {359: 17, 467: 19, 5471: 11}[p]
    block = sigma_power(p, ell - 1)
    only_free_primes(block, floors)
    assert block % 3 == 1 and isqrt(block)**2 < block
    # Both x and y must occur to odd multiplicity.
    correction = prod(1 - Fraction(1, p**(e + 1)) for p, e in floors.items())
    if p in (359, 5471):
        assert block < x_lower**4  # The only possible product is xy.
        low_sum = block + 1 - block * LARGEST_INDEX_BOUND / ratio
        high_sum = block + 1 - block * correction * (1 - Fraction(1, x_lower**5))**2 / ratio
        assert ceil(low_sum) > floor(high_sum)
    else:
        assert block > 10**12 * (2 * 10**31)  # Multiplicity two is impossible.
        check_gap(ratio, correction, x_lower, Fraction(block, x_lower**2))
    return ell


def exclude_row(b, c, u, x_lower, y_split, expected_boxes, *, x_upper=10**12):
    fixed = (*FORCED, 29, b, c, u)
    check_x_lower(fixed, x_lower)
    ratio = TARGET / prod(limiting_index(p) for p in fixed)
    floors = {131: 36, R: 52, 29: 46, b: {251: 28, 359: 16, 467: 18}[b],
              c: {5231: 18, 5237: 18, 719: 22, 491: 28, 5471: 10}[c], u: 10}
    excluded = {}
    if c == 5231:
        check_length_at_5231(fixed, x_lower)
        excluded[c] = (13,)
    if u == 456737:
        block = sigma_power(u, 4)
        only_free_primes(block, fixed)
        assert block % 3 == 1 and block < x_lower**2
        excluded[u] = (5,)

    for p in (29, b, c, u):
        verify_floor(p, floors[p], fixed, x_lower, excluded_lengths=excluded.get(p, ()),
                     witnesses=EXTRA_WITNESSES.get(p))
    for p, final_exponent in ((b, 28), (c, 16)):
        if p in (359, 467, 5471):
            ell = check_exception(p, ratio, floors, x_lower)
            floors[p] = final_exponent
            verify_floor(p, floors[p], fixed, x_lower, excluded_lengths=(ell,),
                         witnesses=EXTRA_WITNESSES[p])

    correction = prod(1 - Fraction(1, p**(e + 1)) for p, e in floors.items())
    check_gap(ratio, correction, x_lower, x_upper * y_split)
    first, last, boxes = large_y_intervals(ratio, correction, x_lower, y_split)
    assert boxes == expected_boxes
    return first, last, boxes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    assert {(29, b, c, u) for b, c, u, *_ in ROWS} == HALF_TRILLION_LISTS
    for row in ROWS:
        first, last, boxes = exclude_row(*row)
        print(f"{row[2]}: x from {first} to {last} at large y, {boxes} empty intervals.", flush=True)
    print("Excluded all seven four-prime lists throughout the nine-prime case.")
    print("The third-largest residual prime is below 500,000,000,000.")
