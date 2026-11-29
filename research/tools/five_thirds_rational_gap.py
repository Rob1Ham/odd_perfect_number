"""Exact rational-gap checks after the nine-prime and high-third-prime proofs.

H(p) is p/(p-1). An ordinary component of exponent e has index
H(p)*(1-p**(-e-1)). The research note derives the bounds replayed here.
"""

from fractions import Fraction
from math import ceil, floor, prod

from five_thirds_fourth_support import (
    FORCED, R, TARGET, abundancy, interval_survivors, is_prime, limiting_index, sigma_power,
)
from five_thirds_high_third import FIRST, SECOND, REMAINING, SHORT_LENGTHS
from five_thirds_nine_support import pocklington


OTHER = (29, 467, 491, 980417)
HALF_TRILLION_LISTS = {
    (29, 251, 5231, 5792861), (29, 251, 5231, 5792867),
    (29, 251, 5231, 5792879), (29, 251, 5231, 5792909),
    (29, 251, 5237, 2553053), (29, 359, 719, 456737), OTHER,
}
LARGEST_INDEX_BOUND = limiting_index(10**151)
# None denotes the entire prime-length sum, with its Pocklington data below.
WITNESSES = {
    29: {**SHORT_LENGTHS[29], 37: 149, 41: 83, 43: 173},
    251: {3: 43, 5: 5, 7: None, 11: 309277, 13: None, 17: None, 19: 2281, 23: 47},
    5237: {3: 79, 5: 71, 7: 7, 11: 11, 13: 3275616059, 17: 17},
    2553041: {3: 19, 5: 5, 7: 7, 11: 23},
    467: {3: 19, 5: 11, 7: 449, 11: None, 13: 157, 17: 137},
    491: {3: 37, 5: 5, 7: 7, 11: 23, 13: 911, 17: 103},
    980417: {3: 7, 5: 11, 7: 673},
}
PRIME_CERTIFICATES = {
    (251, 7): (1609, 1471, 251),
    (251, 13): (11173, 9601, 1609, 1471),
    (251, 17): (1984563001, 349371313, 14517809),
    (467, 11): (24578551, 3409261),
}


def verify_floor(p, exponent, fixed, x_lower, *, excluded_lengths=(), witnesses=None):
    """Every shorter odd length has a divisor forcing a forbidden prime."""
    tested = list(excluded_lengths)
    if witnesses is None:
        witnesses = WITNESSES[p]
    for ell, q in witnesses.items():
        if ell > exponent:
            continue
        assert is_prime(ell)
        block = sigma_power(p, ell - 1)
        if q is None:
            q = block
            pocklington(q, PRIME_CERTIFICATES[p, ell])
        else:
            assert is_prime(q) and block % q == 0
        assert q not in (13, 61, *fixed) and (q < x_lower or q % 3 == 1)
        tested.append(ell)
    assert all(any(length % ell == 0 for ell in tested)
               for length in range(3, exponent + 1, 2))


def fixed_index_bounds(floors, x_lower):
    for p, e in floors.items():
        if p not in FORCED:
            verify_floor(p, e, floors, x_lower)
    assert floors[131] == 36 and floors[R] == 52  # Earlier nine-prime result.
    ratio = TARGET / prod(limiting_index(p) for p in floors)
    correction = prod(1 - Fraction(1, p**(e + 1)) for p, e in floors.items())
    return ratio, correction


def check_gap(ratio, correction, x_lower, product_upper):
    # B*x*y is odd, whereas A*(x-1)*(y-1) is even for ratio A/B.
    assert ratio.denominator % 2 == 1 and ratio.numerator % 2 == 0
    gap = Fraction(1, ratio.denominator * product_upper)
    error = limiting_index(x_lower)**2 * (
        1 - correction + Fraction(2, x_lower**5) + (LARGEST_INDEX_BOUND - 1))
    assert error < gap


def exclude_fixed_list():
    fixed = (*FORCED, *REMAINING)
    x_lower = 17 * 10**11
    # Prove this lower bound before using it to exclude the witness 3275616059.
    verify_floor(29, 36, fixed, REMAINING[-1])
    assert sigma_power(251, 4) % 5 == 0  # The first eligible exponent at 251 is at least six.
    coarse_index = prod(abundancy(p, e) for p, e in zip(fixed, (36, 52, 36, 6, 4, 4)))
    assert coarse_index * (1 + Fraction(1, x_lower)) > TARGET

    floors = {29: 46, 131: 36, 251: 28, 5237: 18, R: 52, 2553041: 12}
    ratio, correction = fixed_index_bounds(floors, x_lower)
    x_upper = 4 * 10**12
    assert limiting_index(x_upper)**2 * LARGEST_INDEX_BOUND < ratio
    y_split = 10**21
    check_gap(ratio, correction, x_lower, x_upper * y_split)
    assert large_y_intervals(ratio, correction, x_lower, y_split) == (
        1788974068055, 1788974071254, 1068)


def large_y_intervals(ratio, correction, x_lower, y_split):
    """Exclude each integer y in the ordered range above the split."""
    # For y >= y_split, bound the factor multiplying H(x) and invert H.
    low = correction * (1 - Fraction(1, x_lower**5))
    high = limiting_index(y_split) * LARGEST_INDEX_BOUND
    assert low <= high < ratio
    first = ceil(ratio / (ratio - low))
    last = floor(ratio / (ratio - high))
    low_factor = correction * (1 - Fraction(1, y_split**5)) / ratio
    high_factor = LARGEST_INDEX_BOUND / ratio
    assert 0 < low_factor <= high_factor
    boxes = 0
    for x in range(first + (5 - first) % 6, last + 1, 6):
        at_four = abundancy(x, 4)
        for low_x, high_x in ((at_four, at_four), (abundancy(x, 6), limiting_index(x))):
            # With c=low_factor*low_x and d=high_factor*high_x, the interval
            # is [1/(1-c), 1/(1-d)]. Cross-multiply to avoid a gcd per endpoint.
            low_den = low_factor.denominator * low_x.denominator
            low_diff = low_den - low_factor.numerator * low_x.numerator
            high_den = high_factor.denominator * high_x.denominator
            high_diff = high_den - high_factor.numerator * high_x.numerator
            assert high_diff > 0 and low_diff > 0
            max_y = high_den // high_diff
            assert max_y * low_diff < low_den
            boxes += 1
    return first, last, boxes


def screen_four_primes(x_lower, expected_count):
    assert limiting_index(x_lower)**2 * LARGEST_INDEX_BOUND < limiting_index(x_lower // 2)
    candidates = interval_survivors(4, cutoff=x_lower // 2)
    assert len(candidates) == expected_count
    possible = set()
    for prefix in candidates:
        assert prefix[0] == 29
        verify_floor(29, 10, (*FORCED, *prefix), x_lower)
        lower = abundancy(131, 36) * abundancy(R, 52) * abundancy(29, 10)
        if lower * prod(abundancy(p, 4) for p in prefix[1:]) < TARGET:
            possible.add(prefix)
    return possible


def exclude_one_trillion():
    x_lower = 10**12
    assert screen_four_primes(x_lower, 11) == {FIRST, SECOND, REMAINING, OTHER}

    # FIRST and SECOND were excluded by the earlier primitive-divisor proof.
    # The preceding check eliminated REMAINING, leaving just OTHER.
    floors = {29: 36, 131: 36, 467: 18, 491: 18, R: 52, 980417: 10}
    assert set(floors) == set((*FORCED, *OTHER))
    ratio, correction = fixed_index_bounds(floors, x_lower)
    x_upper, y_upper = 11 * 10**11, 12 * 10**11
    assert limiting_index(x_upper)**2 * LARGEST_INDEX_BOUND < ratio
    assert limiting_index(x_lower) * limiting_index(y_upper) * LARGEST_INDEX_BOUND < ratio
    check_gap(ratio, correction, x_lower, x_upper * y_upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    exclude_fixed_list()
    print("Excluded (29, 251, 5237, 2553041) for all remaining prime sizes.")
    exclude_one_trillion()
    print("With nine residual primes in the exact-four case, the third-largest is below 10^12.")
    assert screen_four_primes(5 * 10**11, 25) == HALF_TRILLION_LISTS | {FIRST, SECOND, REMAINING}
    print("From 5*10^11 to 10^12, the seven remaining lists all begin with 29.")
