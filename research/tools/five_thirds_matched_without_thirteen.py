"""Exclude both four-length patterns in odd perfect N with 13 not dividing N and ω(N) ≤ 13.

The length at p is its exponent in N plus one. The common prescribed divisors
are 5 at 61, 41 at 131, and 23 at 83. The last divisor is 139 at 47 on the
chain and 23 at 401 on the fork. These force ten named primes including 5.
The exact geometric factorizations are verified using python-flint. All index
comparisons and the exhaustive search below use integer or rational arithmetic.

The length hypotheses force their sources to divide N. A short geometric sum
whose length divides the actual length divides sigma(N)=2N, so each of its odd
prime factors belongs to N. Euler's form makes every exponent even except for
one prime one modulo four whose exponent is also one modulo four. The search
allows each prime its own choice of the Euler exponent, enlarging the domain.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import count, product
from math import isqrt, prod

from five_thirds_twelve_matched_construction import check_prime, component, quotient_prime


SCALE = 10**22
TARGET = 2*SCALE


def ceil_ratio(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def multiply(left, right):
    return left[0]*right[0] // SCALE, ceil_ratio(left[1]*right[1], SCALE)


def index_interval(p, e):
    power = p**e
    numerator = SCALE*(p*power - 1)
    denominator = (p - 1)*power
    return numerator // denominator, ceil_ratio(numerator, denominator)


def limit_upper(p):
    return ceil_ratio(SCALE*p, p-1)


@cache
def exponent_intervals(p, minimum=1, length_divisor=1):
    """All allowed exponents, with the unbounded tail enclosed by the limit p/(p-1)."""
    intervals = []
    for e in count(minimum):
        if (e+1) % length_divisor or (e % 2 and (p % 4 != 1 or e % 4 != 1)):
            continue
        lo, hi = index_interval(p, e)
        if (p-1)*p**e > 10**14:
            # This is only a stopping rule. Monotonicity makes the enclosure
            # valid at every larger exponent, without any estimate on rounding.
            intervals.append((lo, limit_upper(p)))
            return tuple(intervals)
        intervals.append((lo, hi))


def trial_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def named_supports():
    """Return all ten forced bases and each prescribed exponent floor."""
    assert component(61, 4) == 5*131*21491
    common = {
        5: 1, 61: 4, 131: 40, 21491: 1, 83: 22, 47: 1,
        quotient_prime(131, 40, 83): 1, quotient_prime(83, 22, 47): 1,
    }
    chain = {**common, 47: 138, 51431: 1, quotient_prime(47, 138, 51431): 1}
    fork = {**common, 401: 22, quotient_prime(401, 22, 47): 1}
    for known in (chain, fork):
        assert len(known) == 10 and not ({3, 7, 11, 13} & known.keys())
        assert all(check_prime(p) for p in known)
    return {'chain': chain, 'fork': fork}


@dataclass
class Checks:
    prefixes: int = 0
    first_prime_intervals: int = 0
    final_intervals: int = 0
    largest_second_bound: int = 0


def check_prefix(fixed, known, first_primes, checks):
    """Cover zero, one, or two additional primes after all known components."""
    checks.prefixes += 1
    if fixed[0] > TARGET:
        return
    assert fixed[1] < TARGET, ('zero extra primes', fixed)

    # For extras q < r, both limits are bounded by q/(q-1). The cutoff
    # applies to every larger first prime by monotonicity and also works
    # with just one extra prime since the added limit exceeds one.
    def possible_first(q):
        return fixed[1]*q*q >= TARGET*(q-1)**2

    assert not possible_first(1500)
    for q in first_primes:
        if not possible_first(q):
            break
        for iq in exponent_intervals(q):
            pair = multiply(fixed, iq)
            checks.first_prime_intervals += 1
            if pair[0] > TARGET:
                continue
            assert pair[1] < TARGET, ('one extra prime', q, pair)

            # For an actual second prime r, 1+1/r ≤ I(r,e) < r/(r-1).
            # Thus lower/(T-lower) ≤ r ≤ T/(T-upper). Inclusive integer
            # bounds retain possible equalities at the rounding endpoints.
            lower = max(q+1, ceil_ratio(pair[0], TARGET-pair[0]))
            upper = TARGET // (TARGET-pair[1])
            checks.largest_second_bound = max(checks.largest_second_bound, upper)
            for r in range(lower, upper+1):
                if r == 13 or r in known or not trial_prime(r):
                    continue
                for ir in exponent_intervals(r):
                    complete = multiply(pair, ir)
                    checks.final_intervals += 1
                    assert complete[1] < TARGET or TARGET < complete[0], (
                        'two extra primes', q, r, pair, complete)


def check_arm(name, known):
    # Without 3, ten known primes leave at most three more. Their limiting
    # contributions are bounded by those of 7, 11 and 13 in ascending order.
    limit = lambda p: Fraction(p, p-1)
    assert prod(map(limit, known))*prod(map(limit, (7, 11, 13))) < 2

    # Three cannot be Euler's prime. Its exact exponent two would force
    # sigma(3^2)=13 into N. With 13 absent, its exponent is even and ≥4.
    assert component(3, 2) == 13
    first_primes = tuple(q for q in range(7, 1500) if q != 13 and q not in known and trial_prime(q))
    tail = (SCALE, SCALE)
    for p, floor in known.items():
        if p in (5, 47, 61):
            continue
        minimum = max(floor, 2 if p % 4 != 1 else 1)
        tail = multiply(tail, (index_interval(p, minimum)[0], limit_upper(p)))

    checks = Checks()
    groups = (exponent_intervals(3, 4), exponent_intervals(5),
              exponent_intervals(47, known[47], 139 if name == 'chain' else 1),
              exponent_intervals(61, 4, 5))
    for intervals in product(*groups):
        fixed = tail
        for interval in intervals:
            fixed = multiply(fixed, interval)
        check_prefix(fixed, known, first_primes, checks)
    assert checks.prefixes > 0 and checks.first_prime_intervals > 0
    return checks


def check_without_thirteen():
    if not __debug__:
        raise RuntimeError('This verifier requires Python assertions.')
    # Use an ordinary exponent and a permitted Euler exponent, then an
    # exponent well above the final bin, as inclusion controls.
    for p, e in ((3, 4), (5, 1), (5, 5), (47, 30), (61, 1004)):
        exact = Fraction(p**(e+1)-1, (p-1)*p**e)
        assert any(lo <= SCALE*exact <= hi for lo, hi in exponent_intervals(p))
    # Plant completions with zero, one and two extras. The exact rational
    # prefix is rounded both ways exactly as it would be in the main pass.
    for primes, expected in (((), 'zero extra primes'), ((7,), 'one extra prime'),
                             ((7, 11), 'two extra primes')):
        prefix = 2 * Fraction(SCALE, 1) / prod(
            Fraction(p*p+p+1, p*p) for p in primes)
        fixed = (prefix.numerator // prefix.denominator,
                 ceil_ratio(prefix.numerator, prefix.denominator))
        try:
            check_prefix(fixed, set(), (7,), Checks())
        except AssertionError as err:
            assert err.args[0][0] == expected, err
        else:
            raise AssertionError(('missed planted completion', primes))
    return {name: check_arm(name, known) for name, known in named_supports().items()}


if __name__ == '__main__':
    for arm, result in check_without_thirteen().items():
        print(f'{arm}, 13 absent: {result}; no completion with at most 13 primes.')
