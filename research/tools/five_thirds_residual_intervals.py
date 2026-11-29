"""Test an additional order-constrained output of the 61 component.

The prime-output sieve must have enumerated every divisor of Φ_length(61)
through certified_floor. A hypothetical cofactor has at most eight prime
bases and includes the fifth-root supplier p > 10**32 with p**5 = 1 mod 61**3.
"""

from dataclasses import dataclass
from functools import cache
from itertools import product
from math import ceil, floor, gcd, prod

from five_thirds_length191 import WHEEL, WHEEL_PRIMES
from five_thirds_three_large import component_intervals, index, limit, prime


SCALE = 10**30
TARGET = 65*SCALE


@dataclass(frozen=True)
class ResidualCheck:
    excluded: bool
    states: int
    order_candidates: tuple
    obstruction: str | None


def ceil_div(a, b):
    return (a+b-1)//b


def multiply_up(a, b):
    return ceil_div(a*b, SCALE)


@cache
def scaled_bands(base):
    return tuple((floor(SCALE*low), ceil(SCALE*high)) for low, high in component_intervals(base))


def stripped_output(length, factors):
    """Remove every copy of the named prime divisors of the geometric sum."""
    remaining = (61**length-1)//60
    for q in factors:
        if q < 2 or remaining % q:
            raise ValueError(f'{q} is not a new divisor at length {length}')
        while remaining % q == 0:
            remaining //= q
    return remaining


def check_residual_intervals(length, known_primes, certified_floor, *, is_prime=prime):
    """Exclude a prime length, or return the first unresolved relaxed interval.

    known_primes includes every distinct Φ_length(61) prime factor through
    certified_floor, supplied by an independently exhaustive prime scan. It may
    also include larger certified factors. Pass a proven primality predicate
    such as python-flint fmpz.is_prime when those factors exceed trial-division range.
    The tests allow composites among the free bases and residual candidates.
    The reported integer interval endpoints include both boundaries.
    """
    known = tuple(sorted(known_primes))
    if (length <= 61 or length % 6 != 5 or not prime(length)
            or certified_floor < 2 or not 1 <= len(known) <= 5 or len(known) != len(set(known))):
        raise ValueError('Expected a prime length 5 mod 6, a floor of at least two and 1–5 distinct known outputs.')
    if any(q <= 61 or q % 6 != 5 or not is_prime(q) or pow(61, length, q) != 1 for q in known):
        raise ValueError('Invalid known prime, residue or order.')

    if any(q > 10**32 and pow(q, 5, 61**3) == 1 for q in known):
        raise ValueError('A named prime has not been distinguished from the fifth-root supplier.')

    remaining = stripped_output(length, known)
    # If all remaining factors were the large supplier, this fifth power
    # would equal one. The residue proves that some other prime must occur.
    if pow(remaining, 5, 61**3) == 1:
        return ResidualCheck(False, 0, (), 'The fifth-power test does not force a distinct output.')

    max_free = 5-len(known)
    anonymous_limit = ceil(SCALE*limit(certified_floor))
    large_limit = ceil(SCALE*limit(10**32))
    # Every component at 61 has exponent at least 190 on the tested branch;
    # using the exact length for smaller exponents keeps this entry point general.
    initial_low = floor(SCALE*index(61, min(length-1, 190)))
    initial_high = multiply_up(ceil(SCALE*limit(61)), large_limit)
    tested = set()
    states = 0

    def visit(prefix, left, low, high):
        nonlocal states
        states += 1
        if 61*low >= TARGET:
            return None
        high_all = multiply_up(high, anonymous_limit)
        if 61*high_all >= TARGET:
            if left or 61*high >= TARGET:
                return f'Unbounded next prime with {left} additional free bases after {prefix}.'
            # q > certified_floor, I(q,e) >= 1+1/q, and I(q,e) < q/(q-1).
            first = max(certified_floor+1, ceil_div(61*low, TARGET-61*low))
            last = TARGET//(TARGET-61*high)
            # ord_q(61)=length and q=5 mod 6 imply q=2*length+1 mod 6*length.
            first += (2*length+1-first) % (6*length)
            candidates = range(first, last+1, 6*length)
            if last-first >= 6*length*100_000:
                return f'Unresolved residual progression on [{first}, {last}] after {prefix}.'
            for q in candidates:
                if q in known or q in prefix or q in tested:
                    continue
                if pow(61, length, q) == 1:
                    return f'Order test passed for {q} after {prefix}.'
                tested.add(q)
            return None
        if left == 0:
            return None
        # Bernoulli bounds all remaining factors using the least free base.
        first = max(prefix[-1]+1 if prefix else 5, ceil_div(61*low, TARGET-61*low))
        last = left*TARGET//(TARGET-61*high_all)
        first += (5-first) % 6
        candidates = range(first, last+1, 6)
        if last-first >= 6*100_000:
            return f'Unresolved free-base range on [{first}, {last}] after {prefix}.'
        for p in candidates:
            if p in known or (p not in WHEEL_PRIMES and gcd(p, WHEEL) != 1):
                continue
            for lower, upper in scaled_bands(p):
                issue = visit((*prefix, p), left-1, low*lower//SCALE, multiply_up(high, upper))
                if issue is not None:
                    return issue
        return None

    for fixed in product(*(scaled_bands(q) for q in known)):
        low, high = initial_low, initial_high
        for lower, upper in fixed:
            low, high = low*lower//SCALE, multiply_up(high, upper)
        for free in range(max_free+1):
            issue = visit((), free, low, high)
            if issue is not None:
                return ResidualCheck(False, states, tuple(sorted(tested)), issue)
    return ResidualCheck(True, states, tuple(sorted(tested)), None)


def check_one_known_control(is_prime):
    """Check a prime-only relaxed support at length 443, using a proved-prime predicate."""
    length = 443
    anonymous = 2_349_688_224_247_634_033
    powers = ((61, length-1), (14177, 4), (23, 6), (419, 10), (13829, 4),
              (2_495_705_483, 4), (anonymous, 4))
    assert all(is_prime(p) for p, _ in powers)
    assert all(p % 6 == 5 and e % 6 in (0, 4) for p, e in powers if p != 61)
    assert pow(61, length, 14177) == 1
    assert anonymous % (6*length) == 2*length+1
    partial = prod(index(p, e) for p, e in powers)
    assert 61*partial < 65 < 61*partial*limit(10**32)
    assert pow(61, length, anonymous) == 4_456_832_784_232_016
