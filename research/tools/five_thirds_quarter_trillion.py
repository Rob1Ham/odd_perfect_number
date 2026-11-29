"""Check the ranges above 250 billion and 200 billion after the seven-list proof."""

from fractions import Fraction
from functools import cache
from math import ceil, prod

from five_thirds_eight_support import prime_table
from five_thirds_rational_gap import (
    FIRST, FORCED, HALF_TRILLION_LISTS, LARGEST_INDEX_BOUND, R, REMAINING, SECOND, TARGET,
    abundancy, check_gap, interval_survivors, is_prime, limiting_index, sigma_power, verify_floor,
)
from five_thirds_seven_lists import exclude_row


EXCLUDED = HALF_TRILLION_LISTS | {FIRST, SECOND, REMAINING}
FINAL_ROWS = (
    (251, 5231, 5792933, 230 * 10**9, 7 * 10**17, 25726),
    (251, 5471, 116819, 230 * 10**9, 5 * 10**18, 3574),
)
SMALL_SIEVE = prime_table(150000)
TRIAL_PRIMES = tuple(q for q, flag in enumerate(SMALL_SIEVE) if flag) + (
    256019, 309277, 732541, 871037, 1386659, 221162371, 439227293, 1242771839,
    3275616059, 131327761273, 368592716837, 18916862947511, 40165725956981,
)


def product_fits(n, lower, upper):
    """Could n be a product of primes in [lower,upper] that are all 2 modulo 3?"""
    low_power = high_power = residue = 1
    while low_power <= n:
        if n <= high_power and n % 3 == residue:
            return True
        low_power *= lower
        high_power *= upper
        residue = 3 - residue
    return False


@cache
def trial_divisors(block):
    return tuple(q for q in TRIAL_PRIMES if block % q == 0)


def exclude_short_length(p, ell, fixed, x_lower, x_upper, y_upper):
    rest = sigma_power(p, ell - 1)
    for q in (13, 61, *fixed):
        while rest % q == 0:
            rest //= q
    assert rest < 10**151
    if not product_fits(rest, x_lower, y_upper):
        return True
    for q in trial_divisors(rest):
        assert is_prime(q)
        if q < x_lower or q > y_upper or q % 3 == 1:
            return True
        if q > x_upper:  # The factor would have to equal y.
            other = rest
            while other % q == 0:
                other //= q
            if not product_fits(other, x_lower, x_upper):
                return True
    return False


def bounded_row(prefix, x_lower, x_upper):
    fixed = (*FORCED, *prefix)
    ratio = TARGET / prod(limiting_index(p) for p in fixed)
    high = limiting_index(x_lower) * LARGEST_INDEX_BOUND
    if high >= ratio:
        return False  # This comparison alone gives no finite upper bound on y.
    y_upper = ceil(ratio / (ratio - high))
    a, b, c, u = prefix
    floors = {131: 36, R: 52, a: 36 if a == 29 else 30,
              b: {59: 28, 467: 18}.get(b, 22), c: 18 if c == 491 else 16, u: 10}
    for p in prefix:
        # Length divisible by 3 is already impossible in the exact-four branch.
        rejected = {3}
        for ell in (5, 7, 11, 13, 17, 19, 23, 29, 31):
            if ell <= floors[p] and exclude_short_length(p, ell, fixed, x_lower, x_upper, y_upper):
                rejected.add(ell)
        assert all(any(length % ell == 0 for ell in rejected)
                   for length in range(3, floors[p] + 1, 2)), (prefix, p, rejected)
    correction = prod(1 - Fraction(1, p**(e + 1)) for p, e in floors.items())
    check_gap(ratio, correction, x_lower, x_upper * y_upper)
    return True


def screen_range(x_lower, x_upper, expected_raw, expected_tested, *, excluded=EXCLUDED):
    assert limiting_index(x_lower)**2 * LARGEST_INDEX_BOUND < limiting_index(x_lower // 2)
    candidates = interval_survivors(4, cutoff=x_lower // 2)
    assert len(candidates) == expected_raw and excluded <= candidates
    tested = 0
    remaining = set()
    for prefix in sorted(candidates - excluded):
        a, b, c, u = prefix
        if a == 29:
            verify_floor(29, 10, (*FORCED, *prefix), x_lower)
            base_index = abundancy(a, 10) * abundancy(b, 4)
        else:
            assert (a, b) == (47, 59)
            assert all(sigma_power(p, 4) % 11 == 0 for p in (a, b))
            base_index = abundancy(a, 6) * abundancy(b, 6)
        lower = abundancy(131, 36) * abundancy(R, 52) * base_index * abundancy(c, 4) * abundancy(u, 4)
        if lower >= TARGET:
            continue
        tested += 1
        if not bounded_row(prefix, x_lower, x_upper):
            remaining.add(prefix)
    assert tested == expected_tested
    return remaining


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    assert not screen_range(250 * 10**9, 500 * 10**9, 46, 10)
    print("The third-largest residual prime is below 250,000,000,000.")
    assert screen_range(200 * 10**9, 250 * 10**9, 57, 14) == {
        (29, b, c, u) for b, c, u, *_ in FINAL_ROWS}
    for row in FINAL_ROWS:
        first, last, boxes = exclude_row(*row, x_upper=250 * 10**9)
        print(f"{row[2]}: x from {first} to {last} at large y, {boxes} empty intervals.")
    print("The third-largest residual prime is below 200,000,000,000.")
