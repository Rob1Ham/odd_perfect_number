"""Bound the third-largest prime in the exact-four, nine-prime case for each possible minimum."""

from collections import Counter
from fractions import Fraction
from math import ceil, floor, prod

from five_thirds_hundred_billion import (
    PREVIOUS_LISTS, Y_UPPER, correction, exclude_short_length, fixed_floors,
    no_power_pair, scaled_error,
)
from five_thirds_rational_gap import (
    FORCED, LARGEST_INDEX_BOUND, R, TARGET, interval_survivors, is_prime, limiting_index, sigma_power,
)


BILLION = 10**9


def exclude_length_seven(prefix, floors, ratio, x_min, x_end):
    """The remaining part of the fourth prime's block would have to be x*y² or x²*y."""
    u = prefix[-1]
    assert floors[u] == 6
    block = sigma_power(u, 6)
    for q in (13, 61, *floors):
        while block % q == 0:
            block //= q
    assert Y_UPPER < block < min(10**151, x_min**5)
    assert block % 3 == 2 and block % 9 == 5  # Odd multiplicity, and not a cube.
    low = correction(floors) * (1 - Fraction(1, x_min**5))**2 / ratio
    high = LARGEST_INDEX_BOUND / ratio
    for x_power in (1, 2):
        assert no_power_pair(block, x_power, 3 - x_power, x_min, x_end - 1, low, high)
    # Lengths are odd and coprime to three. With 5 and 7 excluded, 11 is next.
    return dict(floors) | {u: 10}


def check_large_y(ratio, g, x_lower, x_end, split):
    """Intersect both index intervals with the permitted integer y range at each x."""
    low = g * (1 - Fraction(1, x_lower**5))
    high = limiting_index(split) * LARGEST_INDEX_BOUND
    assert low <= high < ratio
    first = max(x_lower, ceil(ratio / (ratio - low)))
    last = min(x_end - 1, floor(ratio / (ratio - high)))
    first += (5 - first) % 6
    # Round outward to rationals with a shared power-of-two denominator. Any exact
    # solution still satisfies the relaxed inequalities, including equality at an endpoint.
    precision = 288
    scale = 1 << precision
    low_num = floor(scale * g * (1 - Fraction(1, split**5)) / ratio)
    high_num = ceil(scale * LARGEST_INDEX_BOUND / ratio)
    boxes = 0
    for x in range(first, last + 1, 6):
        # sigma(x^e)/x^e at e=4 and e=6; the upper limiting index is x/(x-1).
        power4 = x**4
        sum4 = (x**5 - 1) // (x - 1)
        power6 = power4 * x * x
        sum6 = sum4 + power4 * x + power6
        endpoints = ((sum4, power4, sum4, power4), (sum6, power6, x, x - 1))
        for lower_sum, lower_power, upper_sum, upper_power in endpoints:
            denominator = lower_power << precision
            lower_diff = denominator - low_num * lower_sum
            upper_denominator = upper_power << precision
            upper_diff = upper_denominator - high_num * upper_sum
            boxes += 1
            if lower_diff <= 0:  # Even H(y)>1 cannot satisfy the lower-index inequality.
                continue
            ymax = Y_UPPER if upper_diff <= 0 else min(Y_UPPER, upper_denominator // upper_diff)
            assert ymax < max(x + 1, split) or ymax * lower_diff < denominator, (x, ymax)
    return boxes


def classify(prefix, x_min, x_end):
    fixed = (*FORCED, *prefix)
    ratio = TARGET / prod(limiting_index(p) for p in fixed)
    floors = {131: 36, R: 52}
    for p in prefix:
        floors[p] = next((e for e in (4, 6, 10)
                          if not exclude_short_length(p, e + 1, fixed, x_min, x_end, Y_UPPER)), 12)
    if correction(floors) * (1 + Fraction(1, x_end)) >= ratio:
        return "lower index", 0

    high = limiting_index(x_min) * LARGEST_INDEX_BOUND
    y_upper = min(Y_UPPER, ceil(ratio / (ratio - high))) if high < ratio else Y_UPPER
    floors, _ = fixed_floors(prefix, ratio, x_min, x_end, y_upper)
    used_triple = False
    while True:
        g = correction(floors)
        if g * (1 + Fraction(1, x_end)) >= ratio:
            return "lower index", 0
        x_lower = max(x_min, floor(g / (ratio - g)) + 1)
        error = scaled_error(ratio, g, x_lower)
        if error * x_end * y_upper < 1:
            return ("three-factor test and gap" if used_triple else "denominator gap"), 0
        split = floor(1 / (x_end * error)) - 1
        if split > x_end and limiting_index(split) * LARGEST_INDEX_BOUND < ratio:
            break
        assert not used_triple, prefix
        floors = exclude_length_seven(prefix, floors, ratio, x_min, x_end)
        used_triple = True

    assert error * x_end * split < 1
    boxes = check_large_y(ratio, g, x_lower, x_end, split)
    return ("three-factor test and intervals" if used_triple else "intervals"), boxes


def check_fourth_prime_window():
    """Bound u uniformly when the four smallest free primes are 29, 251, 5231, u."""
    for base, length, q in ((29, 5, 732541), (29, 7, 7), (251, 5, 5), (5231, 5, 5)):
        assert is_prime(q) and sigma_power(base, length - 1) % q == 0
        assert q == 5 or (q % 3 == 1 and q not in (13, 61))
    floors = {131: 36, R: 52, 29: 10, 251: 6, 5231: 6}
    ratio = TARGET / prod(limiting_index(p) for p in floors)
    low = correction(floors) * (1 + Fraction(1, 25 * BILLION))
    high = limiting_index(5 * BILLION)**2 * LARGEST_INDEX_BOUND
    assert low < ratio and high < ratio
    first = floor(low / (ratio - low)) + 1
    last = ceil(ratio / (ratio - high)) - 1
    primes = [u for u in range(first + (5 - first) % 6, last + 1, 6) if is_prime(u)]
    count = len(primes)
    assert (first, last, count) == (5794131, 5806242, 394)
    print(f"At prefix (29, 251, 5231), {count} fourth primes in [{first:,}, {last:,}] "
          "pass this interval and residue test for x >= 5 billion.")
    return primes


def check_range(x_min, x_end, *, expected_raw, minimum=None):
    assert limiting_index(x_min)**2 * LARGEST_INDEX_BOUND < limiting_index(x_min // 2)
    candidates = interval_survivors(4, minimum=minimum or 29, cutoff=x_min // 2)
    if minimum is not None:
        candidates = {prefix for prefix in candidates if prefix[0] == minimum}
    earlier = candidates & PREVIOUS_LISTS
    assert len(candidates) == expected_raw and len(earlier) == (12 if minimum is None else 0)
    counts = Counter()
    total_boxes = 0
    for prefix in sorted(candidates - earlier):
        reason, boxes = classify(prefix, x_min, x_end)
        counts[reason] += 1
        total_boxes += boxes
        if boxes:
            print(f"{prefix}  {reason}  {boxes:,} intervals", flush=True)
    print(f"[{x_min:,}, {x_end:,}), minimum {minimum or 'unrestricted'}: "
          f"{dict(counts)}, {total_boxes:,} intervals", flush=True)
    return (counts["lower index"],
            counts["denominator gap"] + counts["three-factor test and gap"],
            counts["intervals"] + counts["three-factor test and intervals"], total_boxes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    assert check_range(25 * BILLION, 50 * BILLION, expected_raw=354) == (240, 69, 33, 12084672)
    print("The third-largest residual prime is below 25,000,000,000.")
    assert check_range(5 * BILLION // 2, 25 * BILLION, expected_raw=8, minimum=41) == (
        0, 5, 3, 4399002)
    assert check_range(25 * BILLION // 2, 25 * BILLION, expected_raw=16, minimum=47) == (
        12, 3, 1, 16508)
    assert check_range(5 * BILLION, 25 * BILLION // 2, expected_raw=35, minimum=47) == (
        26, 5, 4, 574974)
    print("At minimum 41 the third-largest prime is below 2,500,000,000.")
    print("At minimum 47 it is below 5,000,000,000.")
    check_fourth_prime_window()
