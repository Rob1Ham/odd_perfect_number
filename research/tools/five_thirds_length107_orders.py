"""Exact order calculations for the length-107 exclusion in the 65/61 cofactor.

Assume that 61*sigma(v) = 65*v, v has at most eight distinct odd prime
factors, 61 is its only prime factor congruent to 1 modulo 3, and 107
divides the exponent length at 61. Nielsen, Theorem 1.6, applied with
d=61, n=65 and k<=8, gives v < 62**65536:
https://mathdept.byu.edu/~pace/BestBound_web.pdf
FiveThirdsPrefixSize also derives this bound in Lean for every cofactor
of index 65/61 with at most eight prime divisors.

The other inputs from the project are the primality and forced occurrence
of Q = (61**107-1)/60 (FiveThirdsLength107), all component exponents being
positive and 0 or 4 modulo 6 (FiveThirdsMordell), at most two primes above
10**17, and an actual prime p > 10**32 of order 5 modulo 61 with 5 dividing
its exponent length (FiveThirdsSmallNonsupplier). Since Q = 1 modulo 61,
Q and p occupy both large slots. This script checks the finite calculations
in the remaining argument. Run with ordinary Python 3, no dependencies.
"""

from math import gcd, isqrt


Q = (61**107 - 1) // 60
SMALL_BASE_LIMIT = 10**17
LENGTH_LIMIT = 393216
NIELSEN_BOUND = 62**65536


def prime_divisors(n):
    """Distinct prime divisors, by trial division for small order indices."""
    factors = []
    for divisor in range(2, isqrt(n) + 1):
        if n % divisor == 0:
            factors.append(divisor)
            while n % divisor == 0:
                n //= divisor
    if n > 1:
        factors.append(n)
    return factors


def nonidentity_roots(order, power):
    """Yield all nonidentity roots of X**order = 1 modulo Q**power."""
    assert order > 1 and (Q - 1) % order == 0 and power >= 1
    modulus = Q**power
    group_size = (Q - 1) * Q**(power - 1)
    divisors = prime_divisors(order)
    # Test the order modulo Q itself. Its powers then give 'order' different
    # roots even after reduction. A degree-order polynomial has at most that
    # many roots in the field. Each root lifts uniquely through Q-powers
    # because Q does not divide the derivative order*X**(order-1).
    for base in range(2, 100):
        generator = pow(base, group_size // order, modulus)
        if pow(generator, order, modulus) == 1 and all(
            pow(generator, order // prime, Q) != 1 for prime in divisors
        ):
            break
    else:
        raise AssertionError(f"No certified generator found for order {order}")
    residue = 1
    for _ in range(1, order):
        residue = residue * generator % modulus
        yield residue
    assert residue * generator % modulus == 1


def maximal_orders(orders):
    return [m for m in orders if not any(n != m and n % m == 0 for n in orders)]


def check_small_sources(orders):
    # A prime base s <= 10**17 has 1 < s < Q. If Q divides sigma(s**e),
    # then ord_Q(s) divides both Q-1 and e+1. The actual exponent shape
    # makes e+1 coprime to 6. Only the maximal orders under divisibility
    # need enumeration, as each smaller-order group occurs inside one.
    maximal = maximal_orders(orders)
    assert maximal == [72323, 142313, 145963, 202337, 249631]
    small = {
        residue
        for order in maximal
        for residue in nonidentity_roots(order, 1)
        if residue <= SMALL_BASE_LIMIT
    }
    assert small == {61**i for i in range(1, 10)}
    print("Maximal small-source orders:", maximal)
    print("Nonidentity representatives at most 10**17:", sorted(small))

    # Since 61**107-1 = 60*Q and Q does not divide 60, the valuation
    # is exactly one at length 107. At any actual multiple L of 107,
    # LTE adds v_Q(L/107) = 0 as 0 < L <= LENGTH_LIMIT < Q.
    assert 61**107 - 1 == 60 * Q and gcd(Q, 60 * 65) == 1
    assert prime_divisors(107) == [107] and 61 % Q != 1
    assert pow(61, 107, Q) == 1 and pow(61, 107, Q**2) != 1


def check_large_source(orders):
    # Q itself supplies no Q and v_Q(v) >= 4. Balance and the valuation
    # count at 61 therefore force Q**3 | sigma(p**f) at the other large
    # prime. If p = 1 mod Q, sigma(p**f) = f+1 mod Q, a contradiction.
    # For m=ord_Q(p)>1, LTE at p**m gives Q**3 | p**m-1 since Q cannot
    # divide (f+1)/m. Also 5*m | f+1 since 5 does not divide Q-1.
    assert (Q - 1) % 5 != 0
    assert 10 ** (32 * (5 * 735 - 1)) > NIELSEN_BOUND
    remaining = [m for m in orders if m <= 734]
    assert remaining == [31, 61, 107]
    minima = {}
    for order in remaining:
        minimum = min(nonidentity_roots(order, 3))
        assert minimum > 10**560
        minima[order] = minimum
        print(f"Least nonidentity representative modulo Q**3 of order {order}: {minimum}")
    assert [len(str(minima[m])) for m in remaining] == [567, 566, 565]

    # Thus p > 10**560 and f >= 5*31-1. The coprime integers p**f and
    # sigma(p**f) both divide 65*v, so their product does too. This gives
    # p**(2*f) < 65*v, contradicting the following integer comparison.
    assert 10 ** (560 * 2 * (5 * min(remaining) - 1)) > 65 * NIELSEN_BOUND


def main():
    if not __debug__:
        raise SystemExit("Run ordinary Python so the arithmetic assertions execute.")
    # 2**e <= v < 2**LENGTH_LIMIT bounds every length e+1, including
    # that of the large supplier. Q is forced by the length at 61.
    assert NIELSEN_BOUND < 2**LENGTH_LIMIT
    assert LENGTH_LIMIT < SMALL_BASE_LIMIT < Q and Q % 61 == 1
    orders = [m for m in range(2, LENGTH_LIMIT + 1) if gcd(m, 6) == 1 and (Q - 1) % m == 0]
    print("All admissible nonidentity order divisors through 393216:", orders)
    check_small_sources(orders)
    check_large_source(orders)
    print("All finite order, valuation-at-61 and size checks passed.")


if __name__ == "__main__":
    main()
