"""Replay a deficient five-thirds candidate passing a fixed modular balance.

The input is specified by a greedy list of prime squares, two prime powers,
and a modular inverse. All reported inequalities use rational arithmetic.
"""

from fractions import Fraction
from math import gcd

from five_thirds_arithmetic import sigma_power
from five_thirds_two_high_suppliers import prime_checker, prime_sieve


MODULUS = 2 * 3 * 5 * 7 * 11 * 13 * 61
SUPPLIER = 23096225552401
LENGTH_AT_THREE = 263
LAST_SQUARE = 4805821


def ordinary_squares(sieve):
    """Keep each eligible square if the resulting index is still below 10/9."""
    total = 1
    sigma = 1
    bases = []
    for q in range(1001, LAST_SQUARE + 1, 2):
        if not sieve[q]:
            continue
        square_sum = q*q + q + 1
        unit = square_sum // (3 if q % 3 == 1 else 1)
        if gcd(unit, 30 * MODULUS) != 1:
            continue
        if 9 * sigma * square_sum >= 10 * total * q*q:
            continue
        bases.append(q)
        sigma *= square_sum
        total *= q*q
    return bases, total, sigma


def sigma_mod(base, length, modulus):
    # Reducing the numerator modulo (base-1)m preserves the quotient modulo m.
    residue = pow(base, length, (base - 1) * modulus)
    return (residue - 1) // (base - 1)


def main():
    sieve = prime_sieve(LAST_SQUARE + 1)
    verify_prime = prime_checker(sieve)
    p = SUPPLIER
    assert verify_prime(p) and p > LAST_SQUARE and p % (30 * MODULUS) == 1
    assert verify_prime(LENGTH_AT_THREE)
    bases, total, square_sum = ordinary_squares(sieve)
    assert len(bases) == 253 and bases[-1] == LAST_SQUARE

    exponent = LENGTH_AT_THREE - 1
    three_sum = sigma_power(3, exponent)
    split_count = sum(q % 3 == 1 for q in bases)
    assert split_count == 131 and exponent > split_count + 1
    unit, remainder = divmod(square_sum, 3**split_count)
    assert remainder == 0 and unit % 3 == 1
    modulus = 30 * MODULUS
    k = total * pow(three_sum * unit, -1, modulus) % modulus
    supplier_length = 5 * 3**(exponent - 1 - split_count) * k
    assert gcd(k, 15) == 1 and k % 3 == 1 and supplier_length % 2 == 1

    def sides(m):
        left = 3 * three_sum * square_sum * sigma_mod(p, supplier_length, m)
        right = 5 * pow(3, exponent, m) * pow(p, supplier_length - 1, m) * total
        return left % m, right % m

    left, right = sides(MODULUS)
    assert left == right
    for prime, valuation in ((3, exponent), (5, 1)):
        for side in sides(prime**(valuation + 1)):
            assert side and side % prime**valuation == 0

    lower = Fraction(three_sum * square_sum, 3**exponent * total)
    upper = lower * Fraction(p, p - 1)
    target = Fraction(5, 3)
    assert target - Fraction(5, 10**12) < lower < upper < target
    left, right = sides(p)
    assert left != 0 and right == 0
    print(f"{len(bases)} ordinary squares, smallest {bases[0]}, largest {bases[-1]}.")
    print(f"3 has exponent {exponent}. The prime {p} has exponent {supplier_length - 1}.")
    print(f"Modulus {MODULUS} passes. Both sides have valuations {exponent} at 3 and 1 at 5.")
    print(f"The index is within 5/10^12 below 5/3. Modulo {p} the residues are {left} and {right}.")


if __name__ == "__main__":
    main()
