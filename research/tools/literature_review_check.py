"""Exact arithmetic for the worked cases in LITERATURE_RESEARCH_OPPORTUNITIES.md.

Run with ordinary Python 3. Pass the authors' curves_maxNS_1000.txt as an
optional argument to recompute the two external table maxima.
"""

from collections import defaultdict
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path
import sys

from euler293_check import FORCED, Q, abundancy, prime_by_trial_division, sigma_power


SUPPORT = tuple(sorted((*FORCED, 13)))
SOURCE_LIMIT = 2**24
SUPPLIER_LIMIT = 10**6


def quadratic(x):
    return x*x + x + 1


def prime_flags(limit):
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return flags


def smooth_values(primes, limit):
    """Generate each supported positive integer through limit exactly once."""
    values = [1]
    for prime in primes:
        expanded = []
        for value in values:
            while value <= limit:
                expanded.append(value)
                value *= prime
        values = expanded
    return values


def check_forced_support():
    assert sigma_power(Q, 5) == 2 * 399**2 * 79 * 86143
    assert sigma_power(3, 2) == 13
    assert all(prime_by_trial_division(p) for p in (*SUPPORT, 587, 3517, 547, 631, Q))
    assert all(s % 3 == 1 for s in SUPPORT)
    lower = abundancy(Q, 5) * abundancy(3, 2) * prod(abundancy(s, 4) for s in SUPPORT)
    assert lower * abundancy(47, 2) > 2
    assert all(pow(p, 73, Q) != 1 for p in (3, 7, 13, 19, 79))
    assert 86143 % Q == 1
    assert sigma_power(86143, Q - 1) % (587 * 3517) == 0
    assert quadratic(587) == 547 * 631
    return abundancy(Q, 5) * abundancy(3, 2) * prod(Fraction(s, s-1) for s in SUPPORT)


def fixed_output_bound():
    cutoff = 10**16
    values = smooth_values(SUPPORT, quadratic(cutoff))
    roots = []
    for value in values:
        d = isqrt(4*value - 3)
        if d*d == 4*value - 3:
            roots.append((d-1) // 2)
    assert sorted(roots) == [0, 2, 3, 9, 11, 18, 23, 30, 68, 102, 293, 653]
    assert len(values) == 50520
    assert all(16*s > 3**4 for s in SUPPORT)
    # For x > cutoff, 1/x < 2 / sqrt(G(x)). Bound the smooth tail
    # by 2 / sqrt(cutoff) times the Euler product at exponent 1/4.
    return Fraction(1, 653) + Fraction(2 * 3**len(SUPPORT), isqrt(cutoff))


def bounded_supplier_check(core):
    """For each eligible r check all possible square sources through 2^24."""
    flags = prime_flags(SOURCE_LIMIT)
    suppliers = [r for r in range(53, SUPPLIER_LIMIT + 1)
                 if flags[r] and r % 3 == 1 and r not in SUPPORT and pow(r, 73, Q) == 1]
    owners = {}
    for r in suppliers:
        power = r
        while power <= quadratic(SOURCE_LIMIT):
            owners[power] = r
            power *= r

    common = []
    sources = defaultdict(list)
    for x in range(53, SOURCE_LIMIT + 1, 6):
        if not flags[x] or x == Q:
            continue
        residual = quadratic(x)
        for s in SUPPORT:
            while residual % s == 0:
                residual //= s
        if residual == 1:
            common.append(x)
        elif residual in owners:
            sources[owners[residual]].append(x)

    # Each listed k/100 is an upper bound for p^(-1/8). The last
    # prime is a lower bound for r, valid uniformly for this estimate.
    ceilings = (79, 73, 70, 58, 25, 61)
    assert all(p * k**8 >= 100**8 for p, k in zip((*SUPPORT, 53), ceilings))
    assert SOURCE_LIMIT**3 == (2**18)**4
    tail = Fraction(33, 32 * 2**18) * prod(Fraction(100, 100-k) for k in ceilings)
    assert tail < Fraction(19, 10000)
    assert len(suppliers) == 9681 and common == [653]
    assert sum(map(len, sources.values())) == 47
    worst = (Fraction(0), 0)
    for r in suppliers:
        mass = sum((Fraction(1, x) for x in common + sources[r]), Fraction(19, 10000))
        assert mass < 1
        upper = core * Fraction(r, r-1) / (1-mass)
        worst = max(worst, (upper, r))
    assert worst[1] == 73 and worst[0] < Fraction(19925, 10000)
    return worst[0]


def check_six_large_components():
    core = check_forced_support()
    fixed = fixed_output_bound()
    case_two = core * Fraction(53, 52) / (1-fixed)
    assert case_two < Fraction(19992, 10000)

    # Sum s^(-1/2) over all SUPPORT-smooth s. Floor square roots give
    # rational upper bounds on the Euler factors.
    assert prod(Fraction(isqrt(s), isqrt(s)-1) for s in SUPPORT) < 5
    extra = Fraction(10, isqrt(SUPPLIER_LIMIT)-1)
    case_large = core * Fraction(SUPPLIER_LIMIT, SUPPLIER_LIMIT-1) / (1-fixed-extra)
    assert case_large < Fraction(19814, 10000)
    case_small = bounded_supplier_check(core)
    print(f"Upper bounds on abundancy: {float(case_two):.9f}, "
          f"{float(case_large):.9f}, {float(case_small):.9f}")

    # The review also gives a sufficient exclusion for any number of extra
    # high components, conditional on two bounds on their reciprocal sums.
    many = core / ((1-Fraction(1, 200)) * (1-fixed-Fraction(10, 999)))
    assert many < Fraction(1992, 1000)


CURVE_ROWS = {
    (7, 13): (57056, 2813730222296448),
    (7, 19): (53760, 358891888985981568),
}


def check_curve_catalogue(path):
    headers = {f"# S = {{2, 3, {p}, {r}}}:": (p, r) for p, r in CURVE_ROWS}
    data = path.read_bytes()
    assert sha256(data).hexdigest() == "18e4efa02d1b8b11f91b0588455caa78e109127a90bfb4934fb62bbd9625473c"
    rows = defaultdict(list)
    pair = None
    for line in data.decode("utf-8").splitlines():
        if line.startswith("# S ="):
            pair = headers.get(line)
        elif pair and line.startswith("("):
            rows[pair].append(int(line[1:line.index(",")]))
    assert {pair: (len(values), max(values)) for pair, values in rows.items()} == CURVE_ROWS
    print("Both catalogue counts and maxima verified.")


def check_question_ten():
    expected = {(7, 13): [(1, 9)], (13, 7): [(1, 9)],
                (7, 19): [(1, 11), (2, 30)], (19, 7): [(1, 11)]}
    for pair, (_, max_c4) in CURVE_ROWS.items():
        for p, r in (pair, pair[::-1]):
            value = r*p
            exponent = 1
            hits = []
            while 256*value - 48 <= max_c4:
                d = isqrt(4*value - 3)
                if d*d == 4*value - 3:
                    x = (d-1) // 2
                    assert quadratic(x) == value
                    hits.append((exponent, x))
                value *= p
                exponent += 1
            assert hits == expected[p, r]
            print(f"p={p}, r={r}, exponent at most {exponent-1}, (exponent, x)={hits}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python so that the arithmetic assertions run.")
    if len(sys.argv) > 2:
        raise SystemExit("Usage: python3 literature_review_check.py [curves_maxNS_1000.txt]")
    if len(sys.argv) == 2:
        check_curve_catalogue(Path(sys.argv[1]))
    check_six_large_components()
    check_question_ten()
