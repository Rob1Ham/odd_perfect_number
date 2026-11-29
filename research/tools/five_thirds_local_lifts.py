"""Construct odd squares that pass the five-thirds equation modulo 30^k.

For d = 3^4 * 61^e with positive even e, 5*d - 3*sigma(d) is exactly
(719*61^e + 121)/20. Modular exponentiation suffices for large e.
"""
import argparse
from fractions import Fraction
from math import gcd

from five_thirds_arithmetic import sigma_power


def numerator_mod(exponent, modulus):
    return (719*pow(61, exponent, modulus) + 121) % modulus


def lift_exponent(prime, target):
    level = 2 if prime == 2 else 1
    exponent, period = 0, 1
    while level < target:
        modulus = prime**(level+1)
        matches = [exponent + digit*period for digit in range(prime)
                   if numerator_mod(exponent + digit*period, modulus) == 0]
        if len(matches) != 1:
            raise ArithmeticError(f"Expected one exponent lift at {prime}^{level+1}")
        exponent, = matches
        period *= prime
        level += 1
    return exponent, period


def witness_congruence(k):
    if k < 1:
        raise ValueError("The precision k must be positive")
    exponent, period = 0, 1
    for prime, target in ((2, k+2), (3, k), (5, k+1)):
        residue, base_period = lift_exponent(prime, target)
        if gcd(period, base_period) != 1:
            raise ArithmeticError("Periods for different primes must be coprime")
        digit = (residue - exponent)*pow(period, -1, base_period) % base_period
        exponent += period*digit
        period *= base_period
    if not exponent:
        exponent = period
    if exponent % 2 or numerator_mod(exponent, 20*30**k):
        raise ArithmeticError("The combined exponent failed the original congruence")
    return exponent, period


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("precisions", nargs="*", type=int, default=[1, 2, 4, 8, 16, 32])
    args = parser.parse_args()
    ceiling = Fraction(121, 81)*Fraction(61, 60)
    if ceiling >= Fraction(5, 3):
        raise ArithmeticError("The construction's strict abundancy ceiling failed")
    for k in args.precisions:
        exponent, period = witness_congruence(k)
        # Cross-check modest examples directly without reducing the formula.
        if exponent <= 5000:
            d = 81*61**exponent
            defect = 5*d - 3*sigma_power(3, 4)*sigma_power(61, exponent)
            if defect <= 0 or defect % (30**k) or 20*defect != 719*61**exponent + 121:
                raise ArithmeticError("Exact divisor sums disagree with the congruence")
        print(f"k={k}: e={exponent} modulo {period}.")
    print(f"All constructed odd squares have abundancy below {ceiling} < 5/3.")


if __name__ == "__main__":
    main()
