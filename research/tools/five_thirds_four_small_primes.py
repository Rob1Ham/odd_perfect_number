"""Bound the first four free prime bases in the eleven-prime 5/3 branch.

Reserve 61 and the required supplier above 10**32. At most six other primes
remain. For four or more, bound the product of their first four in increasing
order. First use broad exponent intervals. Subdivide an interval only when
it fails to certify the proposed product bound. All arithmetic is exact.
"""

from itertools import product
from math import ceil, floor, gcd, prod

from five_thirds_length191 import WHEEL, WHEEL_PRIMES
from five_thirds_three_large import TARGET, component_intervals, index, limit, prime

PRODUCT_BOUND = 59_100_838_626_068_693
PRIME_CUTOFF = 10**17


def check_four_small_primes():
    base_low = index(61, 190)
    base_high = limit(61)*limit(10**32)
    # The first possible base is 5 mod 6. Its index is at least 1+1/p.
    assert ceil(base_low/(TARGET-base_low)) > 17
    prefixes = [0]*4
    splits = 0
    maximum = 0

    def finish(prefix, left, low, high):
        nonlocal maximum
        if low >= TARGET:
            return True
        if high >= TARGET:
            return False
        first = max(prefix[-1]+1, ceil(low/(TARGET-low)))
        last = floor(left*TARGET/(TARGET-high))
        if last < first:
            return True
        bound = prod(prefix)*last
        if bound > PRODUCT_BOUND:
            return False
        maximum = max(maximum, bound)
        return True

    def visit(prefix, left, low, high):
        nonlocal splits
        prefixes[len(prefix)] += 1
        if low >= TARGET:
            return
        if len(prefix) == 3:
            if finish(prefix, left, low, high):
                return
            splits += 1
            for bands in product(*(component_intervals(p) for p in prefix)):
                refined_low = base_low*prod(a for a, _ in bands)
                refined_high = base_high*prod(b for _, b in bands)
                if not finish(prefix, left, refined_low, refined_high):
                    raise ArithmeticError(f'Unresolved fourth base after {prefix}')
            return
        if high >= TARGET:
            raise ArithmeticError(f'Unbounded next base after {prefix}')
        # Bernoulli bounds the product of the remaining geometric limits.
        first = max(prefix[-1]+1 if prefix else 23, ceil(low/(TARGET-low)))
        last = floor(left*TARGET/(TARGET-high))
        for p in range(first+(5-first)%6, last+1, 6):
            if prime(p):
                visit((*prefix, p), left-1, low*index(p, 4), high*limit(p))

    for number_free in (4, 5, 6):
        visit((), number_free, base_low, base_high)
    return maximum, prefixes, splits


def check_rank_rectangles(number_free=6):
    """Independently cover the two final ordered ranks by integer rectangles."""
    scale = 10**24
    target = 65*scale
    bounds = {5: 39_400_559_170_775_813, 6: PRODUCT_BOUND}
    maximum = bounds[number_free]
    counts = [0, 0, 0]
    rectangles = 0

    def upper(fraction):
        return ceil(fraction*scale)

    def multiply_up(a, b):
        return (a*b+scale-1)//scale

    def eligible(p):
        return p in WHEEL_PRIMES or gcd(p, WHEEL) == 1

    def visit(fixed, low, high):
        nonlocal rectangles
        counts[len(fixed)] += 1
        if 61*low >= target:
            return
        if 61*high >= target:
            raise ArithmeticError(f'Unbounded sorted rank at {fixed}')
        left = number_free-len(fixed)
        gap = target-61*low
        first = max(fixed[-1]+1 if fixed else 5, (61*low+gap-1)//gap)
        last = left*target//(target-61*high)
        first += (5-first)%6
        if len(fixed) < 2:
            for p in range(first, last+1, 6):
                if eligible(p):
                    bands = [(index(p, 4), limit(p))]
                    if p == 23:
                        bands = [(index(p, 4), index(p, 4)), (index(p, 6), limit(p))]
                    for a, b in bands:
                        visit((*fixed, p), low*floor(a*scale)//scale, multiply_up(high, upper(b)))
            return
        while first <= last:
            if eligible(first) and 61*(low*floor(index(first, 4)*scale)//scale) < target:
                break
            first += 6
        if first > last:
            return

        def block(lo, hi):
            nonlocal rectangles
            # The third base is at most hi. At lo its geometric multiplier
            # is largest, giving an upper bound for the fourth base.
            margin = target-61*multiply_up(high, upper(limit(lo)))
            if margin <= 0:
                raise ArithmeticError(f'Unbounded fourth base at {fixed}, {lo}')
            fourth = (left-1)*target//margin
            if prod(fixed)*hi*fourth <= maximum:
                rectangles += 1
                return
            if lo == hi:
                raise ArithmeticError(f'Product bound failed at {fixed}, {lo}')
            mid = (lo+hi)//2
            block(lo, mid)
            block(mid+1, hi)

        block(first, last)

    visit((), floor(index(61, 190)*scale), multiply_up(upper(limit(61)), upper(limit(10**32))))
    return maximum, counts, rectangles


def exponent_ceiling():
    # Eight bases: six small opening labels can be chosen. They are 61,
    # the four certified free bases (each below the cutoff since their
    # product is), and one further base below the cutoff. Any extra label
    # below the cutoff uses one of the ten remaining positions.
    start = 1040*61*PRODUCT_BOUND*PRIME_CUTOFF
    assert PRODUCT_BOUND < PRIME_CUTOFF
    assert 16*61**(2*11061) < start**1024 < 16*61**(2*11062)
    # At most seven bases: use the earlier two bases at most 61 and 200.
    # For seven there are at least five small openings and at most nine
    # remaining labels; smaller support can be bounded by the same majorant.
    start_seven = 1040*61*200*PRIME_CUTOFF**3
    assert 16*61**(2*8331) < start_seven**512 < 16*61**(2*8332)
    return 11061-(11061-4)%6


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to retain the arithmetic checks.')
    bound, prefixes, splits = check_four_small_primes()
    print('Product bound:', bound, 'prefixes by depth:', prefixes, 'prefixes subdivided:', splits)
    for number_free in (5, 6):
        print('Rectangle replay with', number_free, 'free bases:', check_rank_rectangles(number_free))
    print('Exponent ceiling under the eleven-prime hypotheses:', exponent_ceiling())
