"""Replay factor restrictions at 29 and 251 on the two-residue-prime branch.

Assume eight residual primes 131, 21491, P and 29 < 251 < c < d < x < P,
with c < 20000 and P > 10**31. All residual prime exponents are at least 4
and are 0 or 4 modulo 6. The only possible divisor-sum outputs outside the
residual primes are 13 and 61. All residual primes are 2 modulo 3. The
length-19 check at 29 covers every second base from 251 through 700. The
prime-output check at 29 uses only the length sieve and works at any exponent of 61.
"""

from fractions import Fraction
from math import gcd, isqrt, prod


FACTOR_19 = (1386659, 157193380600163813309)
PHI_13 = 62779574892815645663533519513
PHI_17 = 249180043038801367302733789834105034017

# Each root has order n-1. Factors are listed with multiplicity.
LUCAS = {
    FACTOR_19[1]: (2, (2, 2, 13, 19, 79, 47279, 42597286601)),
    42597286601: (3, (2, 2, 2, 5, 5, 11, 353, 54851)),
    251059142817757: (14, (2, 2, 3, 3, 3, 7, 13, 43, 251, 1471, 1609)),
    PHI_13: (5, (2, 2, 2, 3, 3, 3, 7, 13, 17, 17, 37, 43, 109, 251, 1471, 1609, 9601, 11173)),
    PHI_17: (10, (2, 2, 2, 2, 2, 3, 3, 7, 17, 17, 109, 251, 1553, 14517809, 349371313, 1984563001)),
}


def verify_prime(n):
    if n not in LUCAS:
        assert 2 <= n <= 2_000_000_000 and all(n % i for i in range(2, isqrt(n) + 1))
        return
    root, factors = LUCAS[n]
    assert prod(factors) == n - 1 and pow(root, n - 1, n) == 1
    for q in set(factors):
        verify_prime(q)
        assert gcd(pow(root, (n - 1) // q, n) - 1, n) == 1


def sigma_power(p, exponent):
    return (p ** (exponent + 1) - 1) // (p - 1)


def component_index(p, e):
    return Fraction(sigma_power(p, e), p**e)


def limit(p):
    return Fraction(p, p - 1)


def check_29():
    # If 19 divides v_29(u)+1, both factors divide u and must occupy d and x.
    d, x = FACTOR_19
    assert sigma_power(29, 18) == d * x
    for p in (d, x):
        verify_prime(p)
        assert p % 3 == 2 and p not in (13, 29, 61, 131, 251, 21491)
    assert 20000 < d < x < 10**31

    target = Fraction(13 * 61**3, 131 * 21491)
    # If c <= 5245, keep the indicated finite powers and drop P.
    lower_terms = ((131, 4), (21491, 4), (29, 6), (251, 4), (d, 1), (x, 1), (5245, 1))
    lower = prod(Fraction(sigma_power(p, a), p**a) for p, a in lower_terms)
    # If c >= 5247, replace every component by its infinite geometric limit.
    upper_bases = (131, 21491, 29, 251, d, x, 5247, 10**31)
    upper = prod(Fraction(p, p - 1) for p in upper_bases)
    assert upper < target < lower and 5246 % 2 == 0
    print("Length divisible by 19 at 29 forces 5245 < c < 5247, which contains no odd prime.")


def check_29_all_second_bases():
    """Only the second and third free prime remain after the two factors of Phi_19."""
    s, x = FACTOR_19
    target = Fraction(13 * 61**3, 131 * 21491)
    upper = prod(map(limit, (131, 21491, 29, s, x, 10**31)))
    lower = prod(component_index(p, e) for p, e in ((131, 10), (21491, 28), (29, 6), (s, 1), (x, 1)))
    for b in range(251, 701):
        r = target / (upper * limit(b))
        assert r > 1
        cap = r / (r - 1)
        n = cap.numerator // cap.denominator
        assert n >= 1 and upper * limit(b) * limit(n+1) <= target
        assert n <= b or lower * component_index(b, 4) * component_index(n, 4) >= target
    print("Length 19 at 29 is impossible for all 450 possible integer second bases in [251,700].")


def check_29_prime_outputs():
    """The order of 29 at an output divides both the length and q-1."""
    primes = [q for q in range(2, 228) if all(q % i for i in range(2, isqrt(q) + 1))]
    for q in primes[:-1]:
        for order in range(1, q):
            if (q - 1) % order == 0 and 19 % order != 0:
                assert any(order % p == 0 for p in primes if p < 97 and p != 19)
    assert [q for q in primes[:-1] if pow(29, 19, q) == 1] == [2, 7]
    assert all(29 % q == 1 for q in (2, 7))
    assert primes[-1] == 227 and 113 in primes and sigma_power(29, 112) % 227 == 0
    print("Every possible prime output from 29 is at least 227. The length 113 gives 227 locally.")


def check_251():
    witnesses = {4: 5, 6: 251059142817757, 10: 309277, 12: PHI_13,
                 16: PHI_17, 18: 2281, 22: 139, 24: 5, 28: 59}
    assert set(witnesses) == {a for a in range(4, 30) if a % 6 in (0, 4)}
    for a, q in witnesses.items():
        verify_prime(q)
        assert sigma_power(251, a) % q == 0
        # 5 is absent from u. A prime 1 mod 3 could only be 13 or 61.
        # Any residual prime strictly between 29 and 251 must be reserved.
        assert (q == 5 or (q % 3 == 1 and q not in (13, 61))
                or (29 < q < 251 and q not in (61, 131)))
    assert sigma_power(251, 12) == PHI_13 and sigma_power(251, 16) == PHI_17
    print("Excluded all nine admissible exponents below 30 at 251.")


def check_251_length_29():
    """At most nine residual primes cannot accommodate a multiple of length 29 at 251."""
    target = Fraction(13 * 61**3, 131 * 21491)
    outputs = (59, 174407, 30838253)
    for q in outputs:
        verify_prime(q)
        assert sigma_power(251, 28) % q == 0 and q % 3 == 2
    fixed = (59, 131, 251, 21491, 174407, 30838253)
    # If another prime is at most 53, these four components alone exceed the target.
    assert prod(component_index(q, 1) for q in (53, 59, 131, 251)) > target
    upper = prod(limit(q) for q in (*fixed, 10**31))
    lower = prod(component_index(q, 4) for q in fixed)
    assert upper * limit(71) < target and upper * limit(113)**2 < target
    bases = [p for p in range(54, 113) if p % 6 == 5 and p not in fixed
             and all(p % i for i in range(2, isqrt(p) + 1))]
    assert bases == [71, 83, 89, 101, 107]
    for a, n in zip(bases, (250, 165, 145, 121, 114)):
        assert upper * limit(a) * limit(n+1) <= target
        assert lower * component_index(a, 4) * component_index(n, 4) >= target
    print("Length 29 at 251 excludes all five possible smallest additional primes at nine or fewer residual primes.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the certificate assertions are checked.")
    check_29()
    check_29_all_second_bases()
    check_29_prime_outputs()
    check_251()
    check_251_length_29()
