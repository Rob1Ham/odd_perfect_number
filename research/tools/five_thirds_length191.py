"""Exact replay for the length-191 branch of the two-residue 65/61 cofactor.

Assume 61*sigma(v) = 65*v, with at most eight distinct prime factors and
61 its only prime factor congruent to 1 modulo 3. In the small-support
5/3 witness family, FiveThirdsSmallNonsupplier supplies a cofactor prime
above 10**32. The exponent shapes come from FiveThirdsMordell.

If 191 divides the exponent length at 61, Phi_191(61) divides sigma(v).
The two prime factors verified below are coprime to 65, so they divide v.
The larger is listed in Richard Brent's factor tables:
https://maths-people.anu.edu.au/~brent/factors.html
The factor 6113 can also be found by testing candidates 382*k+1.

This leaves at most four other prime bases of unrestricted size. Exact
rational bounds rule out all their possible exponent and size intervals.
"""

from math import ceil, floor, gcd, prod

from five_thirds_three_large import TARGET, component_intervals, index, limit, prime


SMALL_FACTOR = 6113
LARGE_FACTOR = 119843358506928431
SUPPLIER_BOUND = 10**32
WHEEL_PRIMES = (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53)
WHEEL = prod(WHEEL_PRIMES)


def check_lucas(n, generator, factors):
    """The supplied prime factors of n-1 certify the generator's full order."""
    assert prod(factors) == n - 1
    assert pow(generator, n - 1, n) == 1
    for q in set(factors):
        assert gcd(pow(generator, (n - 1) // q, n) - 1, n) == 1


def check_forced_primes():
    assert all(prime(p) for p in (2, 3, 5, 7, 11, 109, 191, 197, 903541))
    check_lucas(SMALL_FACTOR, 3, (2, 2, 2, 2, 2, 191))
    intermediate = 5704110352543
    check_lucas(intermediate, 3, (2, 3, 7, 7, 109, 197, 903541))
    check_lucas(LARGE_FACTOR, 7, (2, 5, 11, 191, intermediate))
    output = (61**191 - 1) // 60
    for q in (SMALL_FACTOR, LARGE_FACTOR):
        assert 61 < q and q % 3 == 2 and gcd(q, 65) == 1
        assert pow(61, 191, q) == 1 and 61 % q != 1  # 191 is prime.
        assert output % q == 0 and output % (q*q) != 0
    assert SMALL_FACTOR < 10**17 < LARGE_FACTOR < SUPPLIER_BOUND


def check_four_remaining(lower, upper, reserved, max_free=4):
    """Bound the product of zero to four sorted free components at this prefix."""
    if not 0 <= max_free <= 4:
        raise ValueError("The four-slot replay accepts between zero and four free components.")
    states = [0] * (max_free+1)

    def visit(prefix, left, low, high):
        states[left] += 1
        if low >= TARGET:
            return
        if high >= TARGET:
            raise ValueError(f"Unresolved interval with {left} free slots after {prefix}")
        if left == 0:
            return

        # For the next base s, the prefix times 1+1/s must fit below
        # the target. All remaining indices together are at most
        # (s/(s-1))**left. Bernoulli's inequality gives the upper endpoint.
        first = max(prefix[-1]+1 if prefix else 5, ceil(low / (TARGET-low)))
        last = floor(left*TARGET / (TARGET-high))
        for base in range(first+(5-first) % 6, last+1, 6):
            if base in reserved:
                continue
            # This admits all eligible primes, plus some composites.
            if base not in WHEEL_PRIMES and gcd(base, WHEEL) != 1:
                continue
            for lower, upper in component_intervals(base):
                visit((*prefix, base), left-1, low*lower, high*upper)

    for left in range(max_free+1):
        visit((), left, lower, upper)
    return states


def check_supports():
    # The two omitted large factors make the lower bound strict.
    low = index(61, 190) * index(SMALL_FACTOR, 4)
    high = limit(61) * limit(SMALL_FACTOR) * limit(LARGE_FACTOR) * limit(SUPPLIER_BOUND)
    return check_four_remaining(low, high, {SMALL_FACTOR})


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run ordinary Python so the arithmetic assertions execute.")
    check_forced_primes()
    print("Verified both forced primes and their exact order 191.")
    print("No surviving intervals. States for 0 through 4 remaining slots:", check_supports())
