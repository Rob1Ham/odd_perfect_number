"""Use exact rational intervals to test three large primes in the 65/61 cofactor."""

from fractions import Fraction
from functools import cache
from math import ceil, floor, isqrt


TARGET = Fraction(65, 61)
LARGE = 10**17


@cache
def index(p, exponent):
    return Fraction(p**(exponent + 1) - 1, (p - 1)*p**exponent)


@cache
def limit(p):
    return Fraction(p, p - 1)


@cache
def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


@cache
def component_intervals(p):
    # Every finite exponent below the cutoff is either included or excluded
    # by its residue modulo six. The final interval covers all later exponents.
    parts = []
    exponent = 4
    while True:
        low = index(p, exponent)
        if limit(p) - low < Fraction(1, 10**21):
            parts.append((low, limit(p)))
            return parts
        parts.append((low, low))
        exponent += 2 if exponent % 6 == 4 else 4


def check_supports(cutoff=LARGE):
    terminals = 0

    def check(free, left, low, high):
        nonlocal terminals
        # Omitting three positive prime-power factors makes the initial lower
        # bound strict. Geometric limits make the full upper bound strict.
        if left == 0:
            terminals += 1
            if low < TARGET < high:
                raise ValueError(f"Surviving support interval at {free}")
            return
        if low >= TARGET:
            return
        if high >= TARGET:
            raise ValueError(f"Unbounded next-prime interval after {free}")
        # (1-1/a)^left >= 1-left/a for the least remaining prime a.
        last = floor(left*TARGET / (TARGET - high))
        # Every finite component contributes at least 1+1/a.
        first = max(free[-1]+1 if free else 5, ceil(low / (TARGET - low)))
        for p in range(first + (5 - first) % 6, last + 1, 6):
            if prime(p):
                for lo, hi in component_intervals(p):
                    check((*free, p), left - 1, low*lo, high*hi)

    # Exact small exponents at 61 remove the excess slack from replacing
    # their indices by 61/60. The last interval covers every exponent >= 10.
    for exponent in (4, 6, 8, 10):
        low = index(61, exponent)
        high = (limit(61) if exponent == 10 else low) * limit(cutoff)**3
        for left in range(5):
            check((), left, low, high)
    return terminals


def check_composite_control():
    # With no primality test these bases straddle the target. The first two
    # exponents are exact; the last two intervals include all exponents >= 4.
    a, b = 28079, 517749599
    assert a == 43*653 and b == 41*167*75617
    fixed = index(23, 4)*index(401, 4)
    low = index(61, 106)*fixed*index(a, 4)*index(b, 4)
    high = limit(61)*limit(LARGE)**3*fixed*limit(a)*limit(b)
    assert low < TARGET < high


def check_two_large_control():
    # With two unassigned large primes, the same index bounds straddle the
    # target even for fixed, positive powers at all five other free primes.
    powers = ((23, 22), (401, 10), (28211, 4), (75715043, 4), (69493715096447, 4))
    partial = index(61, 106)
    for p, exponent in powers:
        assert prime(p) and p % 6 == 5
        partial *= index(p, exponent)
    assert partial < TARGET < partial*limit(10**32)*limit(10**18)
    # The actual 23-component nevertheless needs two absent, small primes.
    output = sum(23**i for i in range(23))
    for q in (461, 1289):
        assert prime(q) and output % q == 0
        assert q not in (5, 13, 61) and all(p != q for p, _ in powers)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run ordinary Python so the arithmetic assertions execute.")
    check_composite_control()
    check_two_large_control()
    count = check_supports()
    print(f"Zero surviving prime supports with three primes above {LARGE}. "
          f"Checked {count} terminal intervals across the exponent cases at 61.")
