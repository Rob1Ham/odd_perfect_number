"""Exact upper bounds for deficient, partially balanced 293^5 configurations.

Run with python3 research/tools/euler293_frontier_check.py. Each fixed source's
entire divisor sum is included in the bound. Unassigned output primes are charged
at their limiting abundancies, so their incoming valuations can be absorbed.
"""

from fractions import Fraction
from functools import cache
from math import gcd, prod

from euler293_check import Q, abundancy, prime_by_trial_division, sigma_power


LARGE_19_FACTOR = 100974986546704014563516474586369230337004982214028298769888689881
FACTORS_19 = {
    4: (151, 911),
    80: (3, 3, 3, 3, 127, 523, 29989, 487, 216919, 907471, 362063089,
         3727, LARGE_19_FACTOR),
}
# For each n, the listed distinct prime divisors of n-1 have product > sqrt(n).
# The common Pocklington witness 2 works for every listed factor.
POCKLINGTON = {
    LARGE_19_FACTOR: (595160340960165302130701, 37423349, 13650103),
    595160340960165302130701: (5951603409601653021307,),
    5951603409601653021307: (90175809236388682141,),
    90175809236388682141: (367554451929521,),
    367554451929521: (28144733,),
}


@cache
def check_prime(n):
    if n not in POCKLINGTON:
        assert n < 10**9 and prime_by_trial_division(n)
        return
    factors = POCKLINGTON[n]
    known = prod(factors)
    assert len(set(factors)) == len(factors) and (n - 1) % known == 0
    assert known**2 > n and pow(2, n - 1, n) == 1
    for p in factors:
        check_prime(p)
        assert gcd(pow(2, (n - 1) // p, n) - 1, n) == 1


def sigma_valuation(base, length, target):
    """Compute v_target(sigma(base^(length-1))) without building that integer."""
    exponent = 0
    modulus = target
    while pow(base, length, (base - 1) * modulus) == 1:
        exponent += 1
        modulus *= target
    return exponent


@cache
def primitive_reciprocal_bound(p, d):
    """Charge every primitive prime divisor of Phi_d(p), omitting the Euler prime."""
    # Each such r is 1 modulo 2d (d odd), so 2d+1 <= r. The product of j
    # distinct r's is <= Phi_d(p) <= (p+1)^d. Bit lengths give a safe j.
    count_bound = d * p.bit_length() // ((2 * d + 1).bit_length() - 1)
    cutoff = 1000
    small = (1 + 2 * d * i for i in range(1, cutoff + 1))
    detected = sum((Fraction(1, r) for r in small
                    if r != Q and pow(p, d, r) == 1), Fraction())
    # Counting composite hits is harmless for an upper bound.
    return detected + Fraction(count_bound, 1 + 2 * d * (cutoff + 1))


def supplier_orders(supplier, slots):
    assert 1 <= slots <= 5
    if supplier == 86143:
        return Q**slots, [Q**i for i in range(1, slots + 1)]
    assert supplier == 1229 and supplier % Q != 1
    assert pow(supplier, 73, Q) == 1 and pow(supplier, 73, Q**2) != 1
    assert supplier % 73 != 1
    orders = [Q**i for i in range(1, slots)] + [73 * Q**i for i in range(slots)]
    return 73 * Q**(slots - 1), orders


def check_control(e3, e7, slots_from_86143):
    e19 = 4 if e3 == 2 else 80
    sources = {Q: 5, 3: e3, 7: e7, 19: e19}
    suppliers = {}
    bounds = Fraction()
    for supplier, slots in ((86143, slots_from_86143), (1229, 5 - slots_from_86143)):
        if slots:
            length, orders = supplier_orders(supplier, slots)
            sources[supplier] = length - 1
            suppliers[supplier] = slots
            assert sigma_valuation(supplier, length, Q) == slots
            if supplier == 1229:
                assert sigma_valuation(supplier, length, 73) == 0
            bounds += sum(primitive_reciprocal_bound(supplier, d) for d in orders)
    for p in sources:
        check_prime(p)

    # Account for all incoming multiplicities at every capped source and at 2.
    incoming = {
        r: sum(sigma_valuation(p, e + 1, r) for p, e in sources.items())
        for r in (2, *sources)
    }
    assert incoming[2] == 1 and incoming[3] == e3 and incoming[Q] == 5
    assert all(incoming[r] <= e for r, e in sources.items())

    # Every cyclotomic block at the supplier is included. A nonprimitive
    # prime in these blocks divides its index, so can only be 293 or 73.
    # LTE at 293 was checked above. Check 73 does not occur at all when it
    # is an index divisor. At base 7 exclude the index exception 307 too.
    known = {79, 86143, sigma_power(3, e3), *FACTORS_19[e19]}
    if e7 == 4:
        assert sigma_power(7, 4) == 2801
        known.add(2801)
    else:
        assert e7 == 306 and sigma_valuation(7, 307, 307) == 0
        bounds += primitive_reciprocal_bound(7, 307)
    assert prod(FACTORS_19[e19]) == sigma_power(19, e19)
    for r in known:
        check_prime(r)
    assert sigma_power(Q, 5) == 2 * 3**2 * 7**2 * 19**2 * 79 * 86143

    # Cap the supplier at p/(p-1) to avoid materializing powers with
    # trillions of digits. Other free primes are charged once at that ceiling.
    core = prod(abundancy(p, e) for p, e in sources.items() if p not in suppliers)
    core *= prod(Fraction(p, p - 1) for p in suppliers)
    core *= prod(Fraction(r, r - 1) for r in known.difference(sources))
    assert 0 < bounds < 1
    upper = core / (1 - bounds)  # product(1-1/r) >= 1 - sum(1/r)
    assert upper < 2
    # Display a rounded-up rational bound certified by the exact calculation.
    rounded_up = -((-upper.numerator * 10**6) // upper.denominator)
    print(f"e3={e3}, e7={e7}, e19={e19}, slots={suppliers}, "
          f"H <= {rounded_up}/1000000, incoming={incoming}")


def check_large_lengths():
    # If e+1 has at most four distinct prime factors, all above 100000,
    # the sum over its divisors d>1 of 1/sqrt(d) has this geometric bound.
    assert 300**2 < 100000
    assert Fraction(300, 299)**4 - 1 < Fraction(1, 50)
    core = abundancy(Q, 5) * Fraction(3, 2) * prod(
        Fraction(p, p - 1) for p in (7, 19, 79, 86143, 1229)
    )
    supplier_bound = sum(primitive_reciprocal_bound(p, d)
                         for p in (86143, 1229) for d in supplier_orders(p, 5)[1])
    assert core < Fraction(189, 100) and supplier_bound < Fraction(1, 100)
    assert core / (1 - supplier_bound - Fraction(1, 50)) < 2


def check_inverse_abundancy():
    for e, extra, target, ceiling in (
        (2, 13, Fraction(2159424884693, 1564925682229), Fraction(129300643, 95691456)),
        (6, 1093, Fraction(174913415660133, 131574136205869), Fraction(141325602799, 113202992448)),
    ):
        assert target == 2 / (abundancy(Q, 5) * abundancy(3, e))
        primes = (7, 19, 79, 86143, extra)
        residual = target.denominator
        for p in primes:
            assert residual % p == 0
            while residual % p == 0:
                residual //= p
        assert residual == 1 and ceiling == prod(Fraction(p, p - 1) for p in primes)
        assert ceiling < target


if __name__ == "__main__":
    for prime in (73, 293, 307):
        check_prime(prime)
    assert 86143 % Q == 1
    check_large_lengths()
    check_inverse_abundancy()
    for e3 in (2, 6):
        for e7 in (4, 306):
            for slots_from_86143 in range(6):
                check_control(e3, e7, slots_from_86143)
