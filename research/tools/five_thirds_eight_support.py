"""Exhaust the four exact-61^4 cases with eight distinct residual primes.

First run five_thirds_fourth_support.py for the reduction to four least primes.
All comparisons below use integers or exact fractions. An interval that cannot
be excluded causes the checker to fail. No upper bound is imposed on exponents
or on the largest prime. See the research note for the valuation argument.
"""

from bisect import bisect_left, bisect_right
from functools import cache
from math import floor, isqrt
from typing import NamedTuple

from five_thirds_arithmetic import abundancy, prime_by_trial_division, sigma_power
from five_thirds_fourth_support import CUTOFF, FORCED, R, TARGET, limiting_index


LEAST_PRIMES = (29, 41, 47, 53)
LARGE = 10**31
FOURTH_BASE_LIMIT = 12_000_000
SCALE = 10**50
TARGET_SCALED = TARGET.numerator * SCALE
DEN = TARGET.denominator


def ceiling_div(a, b):
    return -(-a // b)


def last_base_bound(start, possible):
    """Largest admissible integer >= start, or start - 1 if the range is empty."""
    top = start
    while possible(top):
        top *= 2
    bottom = start - 1
    while bottom + 1 < top:
        mid = (bottom + top) // 2
        if possible(mid):
            bottom = mid
        else:
            top = mid
    return bottom


def small_base_bounds(least, remaining_slots=4, fourth_bound=None):
    """Bound the next three bases, reserving a final prime above CUTOFF."""
    maxima = [0, 0, 0]
    lower = abundancy(131, 10) * abundancy(R, 28) * abundancy(least, 4)
    upper = limiting_index(131) * limiting_index(R) * limiting_index(least) * limiting_index(CUTOFF)

    def visit(depth, last, low, high, prefix):
        if low >= TARGET:
            return
        assert high < TARGET
        start = max(last + 1, floor(low / (TARGET - low)) + 1)
        slots = remaining_slots - depth
        end = last_base_bound(start, lambda p: high * limiting_index(p)**slots > TARGET)
        if start > end:
            return
        maxima[depth] = max(maxima[depth], end)
        if depth == 2:
            if fourth_bound is not None:
                fourth_bound(*prefix, end)
            return
        for p in range(start + (5 - start) % 6, end + 1, 6):
            if p not in FORCED and prime_by_trial_division(p):
                visit(depth + 1, p, low * abundancy(p, 4), high * limiting_index(p), (*prefix, p))

    visit(0, least, lower, upper, ())
    if remaining_slots == 4:
        b, c, d = maxima
        assert b < 1000 and c < 20000 < R and d < FOURTH_BASE_LIMIT
    return maxima


def check_valuation_cap():
    half = (R - 1) // 2
    residues = [a for a in range(1, R) if pow(a, half, R) == 1]
    assert len(residues) == half
    for power, expected in ((3, 30_222_405), (9, 25425773744579384113367351296764209)):
        modulus = R**power
        roots = {pow(a, R**(power - 1), modulus) for a in residues}
        assert len(roots) == half and 1 in roots and min(roots - {1}) == expected
        assert all(pow(z, half, modulus) == 1 for z in roots)
        assert expected > (FOURTH_BASE_LIMIT if power == 3 else LARGE)
    assert all(pow(p, half, R) == R - 1 for p in (*LEAST_PRIMES, 131))
    # Bits identify which of d,x,P are 1 modulo R. Only those three can be.
    for mask in range(8):
        j = mask.bit_count()
        base_total = 2 + 2  # b and c
        for bit, weight in enumerate((2, 8, 8)):
            if not mask & (1 << bit):
                base_total += weight
        # At most j orders R,R²,... for each of five possible sources,
        # at most j-1 for each of the j sources that cannot target itself.
        assert base_total + 4*j <= 24 < 27
    # The improved lower exponent of 131 used by the fine interval check.
    assert sigma_power(131, 10) % 23 == 0
    assert sigma_power(131, 12) % 79 == 0 and prime_by_trial_division(79)


def check_nine_prime_cutoff():
    """Bound the largest and least primes at the first remaining factor count."""
    q = 4_353_510_938_419
    assert prime_by_trial_division(q) and q % 3 == 1
    assert sigma_power(R, 28) % q == 0
    # The preceding certificate handles all lengths below 29. A multiple
    # of 29 is now forbidden as well, so R needs at least 29 incoming factors.
    assert R**3 > CUTOFF
    for j in range(8):
        non_one = (7 - j) * (3 + min(2, j))
        one = j * min(2, max(0, j - 1))
        assert non_one + one <= 27 < 29
    # If all six smaller free bases exceed 113, the first six eligible
    # primes already give too little abundancy, even at infinite exponents.
    first_six = [p for p in range(119, 192, 6) if p not in FORCED and prime_by_trial_division(p)]
    assert first_six == [137, 149, 167, 173, 179, 191]
    upper = limiting_index(131) * limiting_index(R) * limiting_index(CUTOFF)
    for p in first_six:
        upper *= limiting_index(p)
    assert upper < TARGET


def prime_table(limit):
    table = bytearray([1]) * (limit + 1)
    table[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if table[p]:
            table[p*p::p] = bytes((limit - p*p) // p + 1)
    return table


def index_floor(p, e):
    power = p**e
    return (p * power - 1) * SCALE // ((p - 1) * power)


def index_ceiling(p):
    return ceiling_div(SCALE * p, p - 1)


def next_exponent(e):
    return e + 2 if e % 6 == 4 else e + 4


class Component(NamedTuple):
    p: int
    exponent: int
    lower: int
    upper: int


def exhaust(least, table, primes, *, remaining_slots=4, larger_primes=None, extra_forbidden=(),
            fixed_exponents=(16, 28), largest_floor=LARGE, excluded_lengths=None):
    # These are trial divisors only. Every exclusion below tests divisibility
    # in the true divisor sum. Omitting a trial divisor merely widens the box.
    trial = set(range(2, 300)) | {732541, 148123, 134707, 5581, 3571, 10099,
                                   12541, 28429, 419, 4969}
    trial.update(extra_forbidden)
    forbidden = sorted(q for q in trial if prime_by_trial_division(q)
                       and q not in (13, 61) and (q < least or q % 3 == 1))

    def prefix_primes(start, end):
        limit = len(table) - 1
        if end > limit and larger_primes is None:
            raise AssertionError(("sieve limit", start, end))
        for i in range(bisect_left(primes, start), bisect_right(primes, end)):
            yield primes[i]
        if end > limit:
            yield from larger_primes(max(start, limit + 1), end)

    @cache
    def first_allowed(p, e):
        lengths = excluded_lengths.get(p, ()) if excluded_lengths else ()
        while True:
            sigma = sigma_power(p, e)
            if all((e + 1) % ell for ell in lengths) and all(sigma % q for q in forbidden):
                return e
            e = next_exponent(e)

    def tail(p, e=4):
        if excluded_lengths and p % 5 == 1 and (e + 1) % 5 == 0:
            e = next_exponent(e)
        if p <= 2000:
            e = first_allowed(p, e)
        return Component(p, e, index_floor(p, e), index_ceiling(p))

    low = index_floor(131, fixed_exponents[0]) * index_floor(R, fixed_exponents[1]) // SCALE
    high = ceiling_div(index_ceiling(131) * index_ceiling(R), SCALE)
    high = ceiling_div(high * index_ceiling(largest_floor), SCALE)
    tests = [0, 0]  # four-small-base visits, exponent subdivisions

    def visit(box, lower, upper, slots):
        if lower * DEN >= TARGET_SCALED:
            return
        remaining_gap = TARGET_SCALED - upper * DEN
        if slots == 0 and remaining_gap >= 0:
            return
        last = box[-1].p
        start = max(last + 1, lower * DEN // (TARGET_SCALED - lower * DEN) + 1)
        if slots >= 2:
            assert remaining_gap > 0, ("unbounded prefix", box)
            end = last_base_bound(start, lambda p: upper * DEN * p**slots >
                                  TARGET_SCALED * (p - 1)**slots)
            for p in prefix_primes(start, end):
                part = tail(p)
                visit((*box, part), lower * part.lower // SCALE,
                      ceiling_div(upper * part.upper, SCALE), slots - 1)
            return
        if slots == 1:
            tests[0] += 1
            if remaining_gap > 0:
                end = (TARGET_SCALED - 1) // remaining_gap
                if end - start <= 8:
                    for p in range(start + (5 - start) % 6, end + 1, 6):
                        if p in FORCED or (p < len(table) and not table[p]):
                            continue
                        # Above the sieve limit we even allow composite bases.
                        part = tail(p)
                        visit((*box, part), lower * part.lower // SCALE,
                              ceiling_div(upper * part.upper, SCALE), 0)
                    return
        # A wide last-prime interval or a surviving leaf needs sharper
        # exponent bounds. Split a tail into its first point and the rest.
        i = max(range(len(box)), key=lambda j: box[j].upper - box[j].lower)
        p, e, low_part, high_part = box[i]
        if high_part - low_part < max(2, SCALE // (10000 * largest_floor)):
            raise AssertionError(("unresolved interval", least, box, slots))
        tests[1] += 1
        fixed = Component(p, e, low_part, low_part + 1)
        visit(box[:i] + (fixed,) + box[i+1:], lower,
              ceiling_div(upper * fixed.upper, high_part), slots)
        rest = tail(p, next_exponent(e))
        visit(box[:i] + (rest,) + box[i+1:], lower * rest.lower // low_part, upper, slots)

    first = tail(least)
    visit((first,), low * first.lower // SCALE, ceiling_div(high * first.upper, SCALE), remaining_slots)
    return tests


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the certificate checks execute.")
    for least in LEAST_PRIMES:
        print(f"Least prime {least}, integer bounds on b,c,d: {small_base_bounds(least)}", flush=True)
    check_valuation_cap()
    check_nine_prime_cutoff()
    print("Verified that P > 10^31 in every remaining eight-prime case.", flush=True)
    print("With nine residual primes, the least is at most 113 and P > 7*10^12.", flush=True)
    table = prime_table(FOURTH_BASE_LIMIT)
    primes = [p for p in range(29, FOURTH_BASE_LIMIT + 1, 6) if table[p] and p not in FORCED]
    for least in reversed(LEAST_PRIMES):
        visits, splits = exhaust(least, table, primes)
        print(f"Excluded {least}: {visits} last-slot visits, {splits} exponent subdivisions.", flush=True)
    print("Verified: the exact-four two-residue-prime family requires at least 13 distinct primes in N.")
