"""Independent two-output test at prime length 233 in the eleven-prime branch.

The support and lifting results give G=Phi_233(61)=q^a*r^b, where the two
primes have FLOOR < q < r < 10^32, q <= 10^17, and both are 467 modulo 1398.
The non-perfect-power certificate implies gcd(a,b)=1; G=2 modulo 3 makes
a+b odd. The other four components and the supplier are enclosed by the
support generator. This replay imposes the product and abundancy constraints
simultaneously, including the entire exponent tails for q and r.

Run python3 research/tools/five_thirds_length233_pairs.py. The controls plant
known prime pairs on both sides of the stationary point and near it. Floating
point proposes a bracket only. Every exclusion uses exact integer comparisons.
"""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from math import exp, gcd, isqrt, log, prod

from five_thirds_length233_large_output import FLOOR
from five_thirds_length233_supports import SCALE, generate_support_intervals
from five_thirds_three_large import index as component_index, limit, prime


OUTPUT = (61**233 - 1) // 60
LARGER_LIMIT = 10**32
SMALLER_LIMIT = 10**17
STEP = 1398
RESIDUE = 467
THRESHOLD_SCALE = 10**46


def ceil_div(n, d):
    return -(-n // d)


def first_true(first, last, predicate):
    """Locate the start of a true suffix; return last+1 when it is empty."""
    stop = last + 1
    while first < stop:
        mid = (first + stop) // 2
        if predicate(mid):
            stop = mid
        else:
            first = mid + 1
    return first


def base_at(index):
    return RESIDUE + STEP * index


@dataclass(frozen=True)
class Exponents:
    a: int
    b: int
    first: int
    last: int
    turn: int


def exponent_interval(output, a, b, low, high):
    """Store q-lattice endpoints and the end of the decreasing branch."""
    first = ceil_div(low - RESIDUE, STEP)
    last = (high - RESIDUE) // STEP
    # For r=(output/q^a)^(1/b), H(q)*H(r) has logarithmic derivative
    # of the same sign as a(q-1)-b(r-1). This expression strictly increases.
    def increasing(i):
        q = base_at(i)
        return q**a * (a*(q-1) + b)**b > output * b**b

    turn = first_true(first, last, increasing) - 1
    return Exponents(a, b, first, last, turn)


def possible_exponents():
    max_sum = 0
    while FLOOR**(max_sum + 1) < OUTPUT:
        max_sum += 1
    pairs = []
    for a in range(1, max_sum):
        for b in range(1, max_sum - a + 1):
            if gcd(a, b) != 1 or (a+b) % 2 == 0:
                continue
            if SMALLER_LIMIT**a * LARGER_LIMIT**b <= OUTPUT:
                continue
            lo = first_true(FLOOR+1, SMALLER_LIMIT, lambda q: q**a * LARGER_LIMIT**b > OUTPUT)
            hi = first_true(FLOOR+1, SMALLER_LIMIT, lambda q: q**(a+b) > OUTPUT) - 1
            if lo <= hi:
                pairs.append(exponent_interval(OUTPUT, a, b, lo, hi))
    return pairs


def exact_sign(output, pair, delta, index):
    """Compare H(q)H(r) to 1+delta/V when q^a*r^b=output, with positive real r."""
    q = base_at(index)
    v = THRESHOLD_SCALE
    u = v + delta
    d = delta*q - u
    if d <= 0:
        return 1

    # H(q)H(r) >= u/v iff r <= u(q-1)/d. The integer brackets for
    # this last fraction usually decide the sign with much smaller powers.
    numerator = u * (q-1)
    base, rem = divmod(numerator, d)
    qa = q**pair.a
    low = qa * base**pair.b
    if low > output:
        return 1
    if low == output:
        return int(rem != 0)
    if qa * (base+1)**pair.b <= output:
        return -1
    difference = qa*numerator**pair.b - output*d**pair.b
    return (difference > 0) - (difference < 0)


def viable_piece(output, log_output, pair, first, last, lower, upper, decreasing, counts):
    """Return every viable lattice index on a monotone piece as a compact range."""
    if first > last:
        return range(0)
    counts['monotone pieces'] += 1
    # Reversing the decreasing half gives a nondecreasing function in j.
    left, right = (-last, -first) if decreasing else (first, last)

    def index(j):
        return -j if decreasing else j

    midpoint = (lower + upper) / (2*THRESHOLD_SCALE)

    def proposal(j):
        q = base_at(index(j))
        r = exp((log_output - pair.a*log(q)) / pair.b)
        x, y = 1/(q-1), 1/(r-1)
        return x + y + x*y >= midpoint

    split = first_true(left, right, proposal)
    if ((split == left or exact_sign(output, pair, lower, index(split-1)) < 0) and
            (split > right or exact_sign(output, pair, upper, index(split)) > 0)):
        return range(0)

    # If either strict outward check fails, include equality and recover
    # the entire possible range by two exact binary searches.
    counts['exact fallbacks'] += 1
    lo = first_true(left, right, lambda j: exact_sign(output, pair, lower, index(j)) >= 0)
    stop = first_true(left, right, lambda j: exact_sign(output, pair, upper, index(j)) > 0)
    return range(1-stop, 1-lo) if decreasing else range(lo, stop)


def control():
    """Use actual prime pairs; check the optimized signs against the polynomial."""
    q = 1_000_000_021_073
    planted = {
        (3, 2): (1_000_000_050_431, 1_500_000_040_463, 3_000_000_081_857),
        (5, 2): (1_000_000_050_431, 2_500_000_096_019, 5_000_000_107_691),
        (8, 5): (1_000_000_050_431, 1_600_000_044_341, 3_200_000_072_837),
    }
    assert all(prime(p) and p % STEP == RESIDUE for p in {q}.union(*planted.values()))
    k = (q - RESIDUE) // STEP
    counts = Counter()
    for (a, b), values in planted.items():
        for r in values:
            output = q**a * r**b
            pair = exponent_interval(output, a, b, base_at(k-50), base_at(k+50))
            scaled = THRESHOLD_SCALE * (Fraction(q*r, (q-1)*(r-1)) - 1)
            lower = scaled.numerator // scaled.denominator
            upper = lower + 1
            found = set()
            for i in viable_piece(output, log(output), pair, pair.first, pair.turn,
                                  lower, upper, True, counts):
                found.add(i)
            for i in viable_piece(output, log(output), pair, pair.turn+1, pair.last,
                                  lower, upper, False, counts):
                found.add(i)
            assert k in found
            for i in range(pair.first, pair.last+1):
                x = base_at(i)
                for delta in (lower, upper):
                    u = THRESHOLD_SCALE + delta
                    d = delta*x - u
                    sign = 1 if d <= 0 else x**a * (u*(x-1))**b - output*d**b
                    assert exact_sign(output, pair, delta, i) == (sign > 0) - (sign < 0)
    assert counts['exact fallbacks'] >= 9


def check_supports(intervals):
    pairs = possible_exponents()
    assert len(pairs) == 194
    counts = Counter()
    log_output = log(OUTPUT)
    at_61 = component_index(61, 232)
    supplier_limit = limit(isqrt(OUTPUT))
    for support in intervals:
        counts['supports'] += 1
        # Check the supplied scale and both outward endpoints against the
        # exact rational limits of this all-tail support.
        low_index = at_61 * prod(component_index(p, e) for p, e in support.components)
        high_index = at_61 * supplier_limit * prod(limit(p) for p, _ in support.components)
        assert support.lower <= SCALE*low_index and SCALE*high_index <= support.upper
        # The support interval already includes the supplier. The actual
        # index at either output is H(p)*(1-p^(-e-1)), with e >= 4.
        lower = (65*SCALE - 61*support.upper)*THRESHOLD_SCALE // (61*support.upper)
        x = 65*SCALE * FLOOR**10
        y = 61*support.lower * (FLOOR**5-1)**2
        upper = ceil_div((x-y)*THRESHOLD_SCALE, y)
        assert 0 < lower <= upper

        # H(q) <= H(q)H(r) <= H(q)^2. Bernoulli supplies the upper cap.
        first = ceil_div(ceil_div(THRESHOLD_SCALE + upper, upper) - RESIDUE, STEP)
        last = (2*(THRESHOLD_SCALE + lower)//lower - RESIDUE)//STEP
        for pair in pairs:
            lo, hi = max(pair.first, first), min(pair.last, last)
            if lo > hi:
                continue
            counts['prefix/exponent combinations'] += 1
            for l, h, decreasing in ((lo, min(hi, pair.turn), True),
                                      (max(lo, pair.turn+1), hi, False)):
                for i in viable_piece(OUTPUT, log_output, pair, l, h, lower, upper, decreasing, counts):
                    counts['integer order candidates'] += 1
                    q = base_at(i)
                    if OUTPUT % q == 0:
                        raise ArithmeticError(f'Unresolved factor {q} at exponents {pair.a}, {pair.b}')
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python so that the certificate checks execute.')
    control()
    counts = check_supports(generate_support_intervals())
    assert counts['supports'] == 4080
    print('Nine planted prime pairs and their direct polynomial sign checks passed.')
    for name in ('supports', 'prefix/exponent combinations', 'monotone pieces',
                 'exact fallbacks', 'integer order candidates'):
        print(f'{name}: {counts[name]}')
