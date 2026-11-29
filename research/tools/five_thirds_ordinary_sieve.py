"""Replay the finite square-index test and the small-prime input to the analytic sieve."""

from fractions import Fraction
from math import gcd, prod

from five_thirds_two_high_suppliers import factorizations, prime_checker, prime_sieve


def square_sum(x):
    return x*x + x + 1


def fixed_class(r):
    return r % 3 == 1 and r % 7 in (2, 4) and r % 5 != 1


def sieve_prefix(bound=500_000):
    primes = prime_sieve(bound + 1)
    certify = prime_checker(primes)
    mask = prod(r for r in range(7, 1001) if primes[r])
    bases = [x for x in range(1001, bound + 1)
             if primes[x] and gcd(square_sum(x), mask) == 1]
    indices = [Fraction(1) for _ in range(3)]
    counts = [0, 0, 0]
    crossing = None

    for start in range(0, len(bases), 200):
        batch = bases[start:start + 200]
        for x, factors in zip(batch, factorizations([square_sum(x) for x in batch]), strict=True):
            if not all(certify(r) for r in factors):
                raise ArithmeticError(f"Uncertified square sum at {x}")
            outputs = set(factors) - {3}
            blocked_square = [r for r in outputs if gcd(square_sum(r), mask) > 1]
            valid = (
                crossing is None and not any(fixed_class(r) for r in outputs),
                all(r % 15 == 1 for r in blocked_square),
                all(r % 15 == 1 and gcd(1 + r + r**2 + r**3 + r**4, mask) == 1
                    for r in blocked_square),
            )
            for test, survives in enumerate(valid):
                if survives:
                    counts[test] += 1
                    indices[test] *= Fraction(square_sum(x), x*x)
            if crossing is None and indices[0] > Fraction(1111, 1000):
                crossing = x

    return crossing, counts, indices


def progression_prefix():
    modulus = 3 * 7 * 13 * 19
    classes = {a for a in range(modulus) if gcd(a, modulus) == 1 and a % 3 == 1
               and any(square_sum(a) % q == 0 for q in (7, 13, 19))}
    primes = prime_sieve(10001)
    selected = {r for r in range(2, 10001) if primes[r] and r % modulus in classes}
    extra = {r for r in range(2, 1001) if primes[r] and r % 3 == 1} - selected
    return len(classes), len(selected), len(extra), sum(10**7 // r for r in selected | extra)


if __name__ == "__main__":
    crossing, counts, indices = sieve_prefix()
    assert (crossing, counts) == (136601, [2456, 4113, 2714])
    assert indices[0] > Fraction(1111, 1000)
    assert Fraction(1073567, 10**6) < indices[1] < Fraction(1073568, 10**6)
    assert Fraction(1049727, 10**6) < indices[2] < Fraction(1049728, 10**6)
    print(f"Fixed six-class sieve first crosses 1111/1000 at {crossing} after {counts[0]} factors")
    print("Successive square and high-role tests through 500000:", counts[1:],
          [float(index) for index in indices[1:]])
    census = progression_prefix()
    assert census == (656, 309, 41, 6844837)
    print("Residue classes, selected primes, additional primes, scaled reciprocal lower sum:", census)
