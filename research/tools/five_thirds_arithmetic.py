"""Exact divisor sums, abundancy indices and trial primality for the 5/3 checks."""

from fractions import Fraction
from math import isqrt


def prime_by_trial_division(n):
    return n >= 2 and all(n % p for p in range(2, isqrt(n) + 1))


def sigma_power(p, e):
    return (p ** (e + 1) - 1) // (p - 1)


def abundancy(p, e):
    return Fraction(sigma_power(p, e), p**e)
