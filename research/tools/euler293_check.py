"""Exact checks accompanying the fixed Euler component 293^5 investigation."""

from fractions import Fraction
from math import gcd, isqrt, prod


Q = 293
K = 79 * 86143
M_BASE = 399 * K
FORCED = (7, 19, 79, 86143)


def prime_by_trial_division(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def sigma_power(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def abundancy(p, e):
    return Fraction(sigma_power(p, e), p**e)


def core_ceiling(e, extra):
    return abundancy(Q, 5) * abundancy(3, e) * prod(
        Fraction(p, p - 1) for p in set(FORCED).union(extra)
    )


def check_exclusions():
    for e, extra, exponents, threshold in (
        (2, 13, 4, 47),
        (6, 1093, 2, 13),
    ):
        core = {*FORCED, extra}
        a = abundancy(Q, 5) * abundancy(3, e) * prod(
            abundancy(p, exponents) for p in core
        )
        excluded = [
            p for p in range(5, threshold + 1)
            if p not in core and prime_by_trial_division(p)
        ]
        assert all(a * abundancy(p, 2) > 2 for p in excluded)
        next_prime = 53 if e == 2 else 17
        assert a * abundancy(next_prime, 2) < 2
        print(f"v3(N)={e}, excluded extra primes: {excluded}")

    for base, length, forbidden in (
        (7, 7, 29), (13, 11, 23), (1093, 5, 11), (1093, 13, 13)
    ):
        assert sigma_power(base, length - 1) % forbidden == 0
    assert all(pow(p, 146, Q) == Q - 1 for p in (3, 7, 13, 19, 79, 1093))
    assert 86143 % Q == 1 and 2 * Q**5 + 1 == 4318849769387


def check_prime_lengths():
    # Remaining prime lengths from 23 onward are covered by the written bound.
    factorizations = {
        3: [13], 7: [1093], 11: [23, 3851], 13: [797161],
        17: [1871, 34511], 19: [1597, 363889],
    }
    assert set(factorizations) | {5} == {
        n for n in range(3, 23) if prime_by_trial_division(n)
    }
    for length, primes in factorizations.items():
        assert all(prime_by_trial_division(p) for p in primes)
        assert prod(primes) == sigma_power(3, length - 1)
        assert core_ceiling(length - 1, primes) < 2
    assert pow(3, 146, Q) == Q - 1  # 293 does not divide a repunit of odd length.
    limiting_base = abundancy(Q, 5) * Fraction(3, 2) * prod(
        Fraction(p, p - 1) for p in FORCED
    )
    assert limiting_base < Fraction(47, 25)
    harmonic = sum((Fraction(1, i) for i in range(1, 9)), Fraction())
    assert (harmonic - Fraction(1, 8)) / 46 < Fraction(3, 50)
    assert harmonic / 48 < Fraction(3, 50)
    assert prod(abundancy(p, e) for p, e in ((3, 4), (7, 2), (11, 2), (19, 2))) == Fraction(127, 63)


def check_modular_witnesses():
    modulus = 3**5 * Q**6
    correction_prime = 40 * modulus + 1
    # Lucas primality certificate: 13 has order correction_prime - 1.
    assert correction_prime - 1 == 2**3 * 5 * 3**5 * Q**6
    assert all(prime_by_trial_division(p) for p in (2, 3, 5, Q))
    assert pow(13, correction_prime - 1, correction_prime) == 1
    for p in (2, 3, 5, Q):
        assert gcd(pow(13, (correction_prime - 1) // p, correction_prime) - 1, correction_prime) == 1
    for e, extra, length in (
        (2, 13, 73569446396605817),
        (6, 1093, 161794909485623025),
    ):
        bases = (*FORCED, extra)
        assert all(prime_by_trial_division(p) for p in (*bases, Q))
        m0 = 3 ** (e // 2) * prod(p**153 for p in bases)
        t0, remainder = divmod(m0, M_BASE)
        assert remainder == 0 and m0 % Q != 0
        sigma0 = sigma_power(3, e) * prod(sigma_power(p, 306) for p in bases)
        rhs0 = Q**5 * K * t0**2
        # m = m0 * correction_prime^((length-1)/2). Its new sigma factor
        # is length mod modulus, and the new square multiplier is 1 there.
        assert length % 2 == 1 and correction_prime % modulus == 1
        assert (sigma0 * length - rhs0) % modulus == 0
        assert core_ceiling(e, [extra]) * Fraction(correction_prime, correction_prime - 1) < 2
        # A factorization-dependent check catches the omitted output without
        # factoring the geometric sum: all its primes are absent from N.
        assert gcd(sigma_power(7, 306), Q * 3 * prod(bases) * correction_prime) == 1
        assert prime_by_trial_division(8597) and sigma_power(7, 306) % 8597 == 0
        print(f"v3(N)={e}, normalized congruence verified mod {modulus}; N is deficient")


if __name__ == "__main__":
    assert prime_by_trial_division(86143)
    assert sigma_power(Q, 5) == 2 * 399**2 * K
    check_exclusions()
    check_prime_lengths()
    check_modular_witnesses()
