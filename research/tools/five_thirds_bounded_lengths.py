"""Sieve possible exponent lengths at 61 in the two-residue, eleven-prime family.

A prime q = 1 mod 3 distinct from 61 and coprime to 65 forbids every length
divisible by ord_q(61) if 61 is not 1 mod q. All generated witnesses are
verified by integer modular exponentiation. The output includes all lengths
surviving this test, not a claim that a surviving length occurs.
"""

from math import gcd, isqrt

PRIME_LIMIT = 2_000_000
COFACTOR_BOUND = 62**65536


def least_prime_factors(limit):
    factors = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] == p:
            for n in range(p * p, limit + 1, p):
                if factors[n] == n:
                    factors[n] = p
    return factors


def order_mod_prime(p, factors):
    order = p - 1
    residual = order
    while residual > 1:
        factor = factors[residual]
        while residual % factor == 0:
            residual //= factor
        while order % factor == 0 and pow(61, order // factor, p) == 1:
            order //= factor
    assert pow(61, order, p) == 1
    return order


def surviving_lengths():
    # 61^(2e) <= 65v, and the maximum admissible exponent is 4 modulo 6.
    assert 61 ** (2 * 32898) < 65 * COFACTOR_BOUND < 61 ** (2 * 32899)
    limit = 32897
    factors = least_prime_factors(PRIME_LIMIT)
    witnesses = {}
    for p in range(7, PRIME_LIMIT + 1, 3):
        if factors[p] != p or gcd(p, 60 * 61 * 65) != 1:
            continue
        order = order_mod_prime(p, factors)
        if order <= limit and gcd(order, 6) == 1:
            witnesses.setdefault(order, p)
    # Public divisibility exclusions supplement the bounded prime sieve.
    # Lengths 53 and 107 also use the eleven-prime hypothesis.
    prior = {11, 13, 17, 19, 23, 25, 29, 31, 35, 41, 47, 53, 59, 71, 83, 89,
             101, 107, 113, 131, 137, 149, 167, 173, 179}
    allowed = []
    for length in range(107, limit + 1, 6):
        if all(length % m for m in prior) and all(length % m for m in witnesses):
            allowed.append(length)
    return witnesses, allowed


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to retain the integer checks.')
    witnesses, surviving = surviving_lengths()
    print(f'{len(witnesses)} distinct forbidden orders with a prime witness ≤ {PRIME_LIMIT}.')
    print(f'{len(surviving)} lengths survive the sieve and the listed project exclusions.')
    print('First 30 surviving lengths:', *surviving[:30])
