"""Exclude [50, 200) billion for the third-largest prime in the exact-four, nine-prime case."""

from fractions import Fraction
from math import ceil, floor, isqrt, prod

from five_thirds_quarter_trillion import EXCLUDED, FINAL_ROWS, exclude_short_length, screen_range
from five_thirds_rational_gap import (
    FORCED, LARGEST_INDEX_BOUND, R, TARGET, interval_survivors, is_prime, large_y_intervals,
    limiting_index, sigma_power,
)


PREVIOUS_LISTS = EXCLUDED | {(29, b, c, u) for b, c, u, *_ in FINAL_ROWS}
Y_UPPER = 2 * 10**31
TAIL_LISTS = {
    (29, 251, 5231, u) for u in (5792981, 5792993, 5793041, 5793077, 5793113)
} | {
    (29, 251, 5237, 2553071), (29, 251, 5237, 2553101), (29, 257, 3557, 280547),
    (29, 281, 1619, 2183501), (29, 281, 1619, 2183507), (29, 467, 491, 980423),
    (47, 59, 1487, 746129),
}


def correction(floors):
    return prod(1 - Fraction(1, p**(e + 1)) for p, e in floors.items())


def no_power_pair(block, x_power, y_power, x_lower, x_upper, low_factor, high_factor):
    """Exclude block = x**x_power * y**y_power under low_factor*H(x)*H(y) <= 1 <= high_factor*H(x)*H(y)."""
    intervals = [(x_lower, x_upper)]
    while intervals:
        left, right = intervals.pop()
        low = low_factor * limiting_index(right)
        if low >= 1:  # H(y) > 1.
            continue
        high = high_factor * limiting_index(left)
        y_low = max(left + 1, ceil(1 / (1 - low)))
        y_high = Y_UPPER if high >= 1 else min(Y_UPPER, floor(1 / (1 - high)))
        if y_low > y_high:
            continue
        if block < left**x_power * y_low**y_power or block > right**x_power * y_high**y_power:
            continue
        if left == right:
            if left % 6 == 5 and block % left**x_power == 0:
                return False  # An unresolved divisor always keeps the length eligible.
            continue
        mid = (left + right) // 2
        intervals.extend(((left, mid), (mid + 1, right)))
    return True


def exclude_mixed_block(p, ell, floors, ratio, x_lower, x_upper):
    block = sigma_power(p, ell - 1)
    for q in (13, 61, *floors):
        while block % q == 0:
            block //= q
    if not (1 < block < 10**151 and block % 3 == 1 and isqrt(block)**2 != block):
        return False
    # If ell divides the length, the exponent at p is at least ell-1.
    conditional = dict(floors)
    conditional[p] = max(floors[p], ell - 1)
    low = correction(conditional) * (1 - Fraction(1, x_lower**5))**2 / ratio
    high = LARGEST_INDEX_BOUND / ratio
    # Only x and y can divide this nonsquare. Their exponents must both be odd.
    total = 2
    while x_lower**total <= block:
        for i in range(1, total, 2):
            if not no_power_pair(block, i, total - i, x_lower, x_upper, low, high):
                return False
        total += 2
    return True


def fixed_floors(prefix, ratio, x_lower, x_upper, y_upper=Y_UPPER):
    fixed = (*FORCED, *prefix)
    floors = {131: 36, R: 52}
    targets = {}
    missing = {}
    for p in prefix:
        # The precision target determines how many short lengths to try.
        target = next(e for e in range(4, 100, 2) if p**(e + 1) >= 10**64)
        targets[p] = target
        # All lengths are odd, greater than one, and coprime to three in this branch.
        missing[p] = [ell for ell in range(5, target + 1, 2) if is_prime(ell)
                      and not exclude_short_length(p, ell, fixed, x_lower, x_upper, y_upper)]
        floors[p] = missing[p][0] - 1 if missing[p] else target

    # Improve a floor only after all smaller prime length divisors have been excluded.
    changed = True
    excluded_blocks = []
    while changed:
        changed = False
        for p in prefix:
            while missing[p]:
                ell = missing[p][0]
                if not exclude_mixed_block(p, ell, floors, ratio, x_lower, x_upper):
                    break
                excluded_blocks.append((p, ell))
                missing[p].pop(0)
                floors[p] = missing[p][0] - 1 if missing[p] else targets[p]
                changed = True
    return floors, excluded_blocks


def scaled_error(ratio, g, x_lower):
    """Return B times the error bound divided by the minimum numerator gap of three."""
    # Bxy-A(x-1)(y-1) is odd and divisible by three.
    a, b = ratio.as_integer_ratio()
    assert a % 2 == 0 and b % 2 == 1 and a % 3 == b % 3 != 0
    error = limiting_index(x_lower)**2 * (1 - g + Fraction(2, x_lower**5) + LARGEST_INDEX_BOUND - 1)
    return b * error / 3


def check_tail(prefix, x_lower, x_upper):
    ratio = TARGET / prod(limiting_index(p) for p in (*FORCED, *prefix))
    floors, excluded_blocks = fixed_floors(prefix, ratio, x_lower, x_upper)
    g = correction(floors)
    assert g < ratio
    # The true index is greater than the fixed lower index times (1+1/x).
    x_lower = max(x_lower, floor(g / (ratio - g)) + 1)
    assert x_lower <= x_upper
    error = scaled_error(ratio, g, x_lower)
    y_split = floor(1 / (x_upper * error)) - 1
    assert x_upper < y_split and error * x_upper * y_split < 1
    _, _, cells = large_y_intervals(ratio, g, x_lower, y_split)
    return cells, excluded_blocks


def check_fifty_billion():
    x_lower, x_upper = 50 * 10**9, 100 * 10**9
    assert limiting_index(x_lower)**2 * LARGEST_INDEX_BOUND < limiting_index(x_lower // 2)
    candidates = interval_survivors(4, cutoff=x_lower // 2)
    assert len(candidates) == 203 and PREVIOUS_LISTS <= candidates
    low_rejects = bounded_rejects = tails = cells = 0
    for prefix in sorted(candidates - PREVIOUS_LISTS):
        fixed = (*FORCED, *prefix)
        ratio = TARGET / prod(limiting_index(p) for p in fixed)
        floors = {131: 36, R: 52}
        for p in prefix:
            # The first four admissible exponents are 4, 6, 10 and 12.
            floors[p] = 12
            for e in (4, 6, 10):
                if not exclude_short_length(p, e + 1, fixed, x_lower, x_upper, Y_UPPER):
                    floors[p] = e
                    break
        if correction(floors) * (1 + Fraction(1, x_upper)) >= ratio:
            low_rejects += 1
            continue
        high = limiting_index(x_lower) * LARGEST_INDEX_BOUND
        if high < ratio:
            y_upper = ceil(ratio / (ratio - high))
            floors, _ = fixed_floors(prefix, ratio, x_lower, x_upper, y_upper)
            assert scaled_error(ratio, correction(floors), x_lower) * x_upper * y_upper < 1
            bounded_rejects += 1
        else:
            boxes, _ = check_tail(prefix, x_lower, x_upper)
            print(f"{prefix}: {boxes} empty large-y intervals.", flush=True)
            cells += boxes
            tails += 1
    return low_rejects, bounded_rejects, tails, cells


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    x_lower, x_upper = 100 * 10**9, 200 * 10**9
    rows = screen_range(x_lower, x_upper, 108, 29, excluded=PREVIOUS_LISTS)
    assert rows == TAIL_LISTS
    total_cells = 0
    for prefix in sorted(rows):
        cells, blocks = check_tail(prefix, x_lower, x_upper)
        total_cells += cells
        print(f"{prefix}: {cells} empty intervals, {len(blocks)} additional length exclusions.", flush=True)
    assert total_cells == 196356
    print(f"Excluded the entire range with {total_cells} empty large-y intervals.")
    print("The third-largest residual prime is below 100,000,000,000.")
    assert check_fifty_billion() == (141, 33, 17, 1814210)
    print("The third-largest residual prime is below 50,000,000,000.")
