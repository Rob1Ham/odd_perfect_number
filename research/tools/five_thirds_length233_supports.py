"""Generate surviving ordinary-prime supports for the bounded length-233 case.

The cofactor index is 65/61. Reserve 61^232, two distinct divisors q<r of
G=(61^233-1)/60 above the certified floor, and a distinct supplier p>sqrt(G).
The bounded-r reduction gives this stronger supplier bound. It matters at
the 10^46 scale used here. Zero to four ordinary bases remain. Exact prime
power divisor sums may use only the factors of 65, 61, G, the ordinary bases
and p. A sum below sqrt(G) cannot contain p.

Run with Python's standard library:
  python3 research/tools/five_thirds_length233_supports.py
"""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from math import ceil, floor, gcd, isqrt, prod

from five_thirds_length233_large_output import FLOOR, ceil_div
from five_thirds_three_large import index, limit, prime


SCALE = 10**46
TARGET = 65*SCALE
OUTPUT = (61**233-1)//60


@dataclass(frozen=True, order=True)
class SupportInterval:
    lower: int
    upper: int
    # Each pair contains the prime and the least exponent of its surviving tail.
    components: tuple[tuple[int, int], ...]


def strip_factors(value, allowed):
    while True:
        common = gcd(value, allowed)
        if common == 1:
            return value
        value //= common


def multiply_up(a, b):
    return ceil_div(a*b, SCALE)


@cache
def exponent_bands(p):
    """Positive exponent codes are exact. Negative codes denote inclusive tails."""
    bands = []
    e = 4
    while True:
        denominator = (p-1)*p**e
        numerator = SCALE*(p**(e+1)-1)
        lo = numerator//denominator
        if denominator > 10**32:
            return tuple(bands + [(lo, ceil_div(SCALE*p, p-1), -e)])
        bands.append((lo, ceil_div(numerator, denominator), e))
        e += 2 if e%6 == 4 else 4


@cache
def outside_fixed(p, e):
    divisor_sum = (p**(e+1)-1)//(p-1)
    if divisor_sum >= isqrt(OUTPUT):
        raise ArithmeticError('An exact divisor sum could contain the large supplier.')
    return strip_factors(divisor_sum, 65*61*OUTPUT)


@cache
def generate_support_intervals():
    """Return sorted outward intervals and all ordinary bases with their minimum exponents.

    Each endpoint is in units of 1/SCALE. The interval covers the 61 component,
    ordinary components and supplier, omitting q and r. All allowed exponents
    have residue zero or four modulo six.
    """
    initial = index(61, 232)*SCALE
    # The omitted supplier index exceeds 1 and is below H(p). Its excess
    # changes the scaled 61 index by less than one unit, since p>sqrt(G).
    assert initial/(isqrt(OUTPUT)-1) < 1
    anonymous = ceil(SCALE*limit(FLOOR))
    two_outputs = multiply_up(anonymous, anonymous)
    rows = []
    discarded = Counter()
    terminals = 0

    def visit(components, left, low, high):
        nonlocal terminals
        if 61*low >= TARGET:
            return
        cap = multiply_up(high, two_outputs)
        if 61*cap >= TARGET:
            if left or 61*high >= TARGET:
                raise ArithmeticError(f'Unbounded index interval after {components}')
            terminals += 1
            radical = prod(p for p, _ in components)
            exact = [(p, e) for p, e in components if e > 0]
            if any(strip_factors(outside_fixed(p, e), radical) != 1 for p, e in exact):
                discarded[len(exact)] += 1
                return
            if exact:
                raise ArithmeticError(f'An exact exponent survived at {components}')
            rows.append(SupportInterval(low, high, tuple((p,-e) for p,e in components)))
            return
        if not left:
            return
        # Lower index uses 1+1/p. Bernoulli bounds all remaining free primes.
        first = max(components[-1][0]+1 if components else 5, ceil_div(61*low, TARGET-61*low))
        last = left*TARGET//(TARGET-61*cap)
        for p in range(first+(5-first)%6, last+1, 6):
            if prime(p):
                for lower, upper, code in exponent_bands(p):
                    visit((*components, (p,code)), left-1, low*lower//SCALE, multiply_up(high, upper))

    for free in range(5):
        visit((), free, floor(initial), ceil(initial)+1)
    assert terminals == 345_781 and discarded == {1: 44_992, 2: 147_565, 3: 148_248, 4: 896}
    assert len(rows) == len({r.components for r in rows}) == 4080
    return tuple(sorted(rows))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to retain the certificate checks.')
    result = generate_support_intervals()
    print(f'{len(result)} ordinary supports survive, each in one all-tail interval.')
