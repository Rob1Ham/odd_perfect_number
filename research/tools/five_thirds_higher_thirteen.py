"""Replay the proposed two-high-prime exclusion when the 13 exponent is at least four.

The index bound and the reason the finite cases suffice are in research/IDEAS.md.
All prime factors used in the finite exclusions are checked with prime_checker.
"""
from fractions import Fraction
from functools import cache
from math import gcd, isqrt

from five_thirds_arithmetic import sigma_power
from five_thirds_two_high_suppliers import factorizations, prime_checker, prime_sieve


def square_sum(x):
    return x*x + x + 1


def check_ceiling():
    # G(x)=13^a for a<6 and x prime leaves only x=3.
    for exponent in range(6):
        power = 13**exponent
        x = isqrt(power)
        if x > 1 and square_sum(x) == power and (x, exponent) != (3, 1):
            raise ArithmeticError((x, exponent))
    # At most two exceptional squares have a factor r in their output.
    # Regular squares are summed by their distinct pairs of exponents at 13,p.
    reciprocal_sum = Fraction(2, 200) + Fraction(3, 2*2196) + Fraction(3, 2*49)*Fraction(50, 49)
    ceiling = Fraction(2500, 2499)*Fraction(200, 199)/(1-reciprocal_sum)
    if ceiling >= Fraction(180, 169):
        raise ArithmeticError(f"Index ceiling {ceiling} does not give a contradiction")
    return ceiling


def possible_suppliers(sieve, factors):
    small = {p for p in range(7, 2500) if sieve[p] and p % 15 == 1}
    split = {r for r in range(7, 201) if sieve[r] and r % 3 == 1 and r != 13}
    for x in range(7, 201):
        if sieve[x] and x % 3 == 2:
            split.update(factors(square_sum(x)) - {13})
    larger = set()
    for r in split:
        if r % 3 != 1:
            raise ArithmeticError(f"Unexpected quadratic divisor {r}")
        out = square_sum(r)//3
        for p in factors(out):
            if p >= 2500 and p % 15 == 1:
                larger.add((p, r))
    return small, larger


def obstruction(p, factors):
    # A prime divisor q of Phi_5(p) must itself occur squared. A split q
    # forces r=q. An inert q can force r through a prime factor of G(q).
    for q in sorted(factors(sigma_power(p, 4)) - {5}):
        if q % 5 != 1 or q in (3, 5, 13, p):
            raise ArithmeticError(f"Unexpected fifth-block divisor {q} at {p}")
        candidates = {q} if q % 3 == 1 else factors(square_sum(q)) - {13, p}
        for r in sorted(candidates):
            if r % 3 != 1:
                raise ArithmeticError(f"Unexpected putative split prime {r}")
            if square_sum(r) % p != 0:
                return q, r
    raise ArithmeticError(f"No exclusion witness at supplier {p}")


def direct_construction(p, r):
    # T contains the Euler prime, both higher powers, and the unique split square.
    # The reconstruction fixes U even before factoring any proposed square tail.
    fixed = 5*13**4*p**4*r**2
    divisor_sum = 6*sigma_power(13, 4)*sigma_power(p, 4)*square_sum(r)
    tail = divisor_sum // gcd(2*fixed, divisor_sum)
    root = isqrt(tail)
    if root*root == tail:
        raise ArithmeticError(f"The tail at ({p},{r}) still needs its divisor-sum check")
    return len(str(tail)), tail % 16


def main():
    sieve = prime_sieve(5000)
    is_prime = prime_checker(sieve)

    @cache
    def factors(n):
        row, = factorizations([n])
        if not all(is_prime(q) for q in row):
            raise ArithmeticError(f"Uncertified factor of {n}")
        return set(row)

    ceiling = check_ceiling()
    small, larger = possible_suppliers(sieve, factors)
    if len(small) != 43 or larger != {(3571, 103), (990151, 1723), (8715961, 5113)}:
        raise ArithmeticError(f"Unexpected finite alternatives: {small}, {larger}")
    candidates = small | {p for p, _ in larger}
    witnesses = [obstruction(p, factors) for p in sorted(candidates)]
    two_steps = sum(q != r for q, r in witnesses)
    print(f"Index ceiling {ceiling} < 180/169. Small suppliers {len(small)}. Larger pairs {sorted(larger)}.")
    print(f"All {len(witnesses)} suppliers excluded in the replay, {two_steps} via a second prime output.")
    for p, r in sorted(larger):
        digits, residue = direct_construction(p, r)
        print(f"({p}, {r}): reconstructed {digits}-digit tail is nonsquare, residue {residue} modulo 16.")


if __name__ == "__main__":
    main()
