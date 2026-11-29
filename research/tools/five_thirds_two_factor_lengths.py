"""Restrict the unfactored geometric sums at seven remaining lengths.

In the two-residue, eleven-prime branch, each of these sums must be
q^a r^b. The two distinct primes differ from the mandatory supplier, and
their positive multiplicities have opposite parity. Run with python-flint.
"""

from math import gcd, isqrt

from five_thirds_one_output_family import exclude_supplier_pair, fifth_roots
from five_thirds_prime_outputs import prime_outputs


LENGTHS = (569, 587, 641, 647, 659, 887, 941)
FLOOR = 10**9


def two_factor_constraint(length):
    """Assume the complete scan found no output through FLOOR."""
    from flint import fmpz

    g = (61**length - 1) // 60
    assert fmpz(length).is_prime() and length % 6 == 5 and gcd(g, 65 * 61) == 1
    assert g % 3 == 2 and gcd(g, 2) == 1
    assert pow(fmpz(2), fmpz(g - 1), fmpz(g)) != 1 and not fmpz(g).is_perfect_power()
    # Thus at least two distinct primes occur. The two-factor test proves
    # that at least two differ from the chosen eighteenth-lift supplier s.
    assert exclude_supplier_pair(length, g, FLOOR) is None
    # At most three cofactor primes exceed 600 million. The two outputs
    # q,r and s exhaust those places, so G has no other prime divisors.
    # If either q or r were a fifth root modulo 61^18, it would exceed
    # 10^17 (the identity class starts at 1+61^18). The other output would
    # satisfy x^(5b) = G^5 modulo 61^18, whether or not s divides G.
    # The first stage of exclude_supplier_pair checks every such b and
    # places x above 10^17 as well, contradicting the two-large-prime cap.
    assert min(x for x in fifth_roots(10) if x != 1) > 10**17
    # At most one outside ordinary base exceeds 10^17. Its fifth lift
    # is at most 17, and five other nonidentity contributions are <=9.
    # All seven length contributions are <=7, including identity bases.
    height = length - 2 - 17 - 5 * 9 - 7 * 7
    modulus = 61**height
    root = isqrt(g)
    for x in fifth_roots(height):
        divisor = modulus + 1 if x == 1 else x
        complement = g * pow(x, -1, modulus) % modulus
        assert divisor > root and complement > root
    # Hence s cannot divide G. Both remaining primes are 2 modulo 3, so
    # their multiplicities sum to an odd integer and one prime is repeated.
    return height


def check_two_factor_lengths(outputs):
    small = {(n, q) for n, q in outputs if n in LENGTHS and q <= FLOOR}
    assert not small
    return {n: two_factor_constraint(n) for n in LENGTHS}


def check_length_569_exclusion(*, recertify_floor=True):
    """Transfer the 233 support enumeration, then test every remaining power of 23."""
    from five_thirds_length233_exclusion import check_component_at_23
    from five_thirds_length233_large_output import progression_product_gcd
    from five_thirds_length233_supports import generate_support_intervals
    from five_thirds_length383 import check_support_transfer

    length, block = 569, 32768
    if recertify_floor:
        assert progression_product_gcd(length, block) == 1
    floor = 1 + 2 * length * block**2
    assert two_factor_constraint(length) == 456
    finite = check_support_transfer(length, floor)
    supports = generate_support_intervals()
    union, orders, exponents = check_component_at_23(
        (row.components for row in supports), length_at_61=length)
    assert (finite, len(supports), union, orders, exponents) == (425076, 4080, 4136, 21, 26659)
    return floor, len(supports), exponents


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to retain the certificate checks.')
    print(check_two_factor_lengths(prime_outputs(LENGTHS, FLOOR)))
