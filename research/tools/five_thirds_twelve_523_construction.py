"""A deficient twelve-prime integer at exponent length 523 at 23.

Set N = 5 * 3^2 * 13^2 * v. All nine primes in v are specified below.
Four exceed 100,000,000. The 23-component contains its published prime
50213368517597. Its remaining cofactor is kept as an integer.

Factor sources: the base-23, exponent-523 row of the Ochem–Rao tables
(https://www.lirmm.fr/~ochem/opn/) and Brent's updated factors file
(https://maths-people.anu.edu.au/~brent/factors.html). The exact geometric
identity at 61 was verified in OddPerfect/FiveThirdsLength107.lean.
The other component identities and divisibilities are checked here.

Run with Python 3 and python-flint. FLINT proves primality of the listed
bases. All index bounds, geometric sums and divisibility tests are exact.
"""

from fractions import Fraction
from math import gcd, isqrt, prod

from flint import fmpz


CUTOFF = 10**8
PUBLISHED_523 = 50213368517597
SUPPLIER = int(
    '459001976398693157582072465594405222520146829717504646808930989212749673'
    '935500361456013915829158495306596156094480948540438974506933779542777742'
    '102699329067463589547510869231386250132645819363'
)


def geometric(p, length):
    return (p**length - 1) // (p - 1)


def prime_flags(bound):
    flags = bytearray(b'\x01') * (bound + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (bound - p*p) // p)
    return flags


def small_prime_factors(p, length, flags):
    """All prime divisors up to the cutoff of a component of odd prime length."""
    assert length >= 3 and length % 2 and flags[length]
    # A divisor q of p-1 divides the sum exactly when q equals length.
    hits = [length] if (p-1) % length == 0 else []
    # All other prime divisors have p of order length. They are odd, so
    # their predecessor is divisible by twice this odd order.
    for q in range(2*length+1, len(flags), 2*length):
        if flags[q]:
            residue = p % q
            if residue != 1 and pow(residue, length, q) == 1:
                hits.append(q)
    return tuple(hits)


def valuation(n, p):
    result = 0
    while n % p == 0:
        result += 1
        n //= p
    return result


def verify():
    if not __debug__:
        raise RuntimeError('Run this verifier with assertions enabled.')
    q107 = geometric(61, 107)
    q5 = 547434305176305182261
    assert geometric(228731, 5) == 5*q5
    assert geometric(23, 523) % PUBLISHED_523 == 0

    lengths = {23: 523, 61: 107, 401: 17, 32189: 13, 228731: 5,
               q107: 5, PUBLISHED_523: 31, q5: 7, SUPPLIER: 5}
    assert len(lengths) == 9 and {3, 5, 13}.isdisjoint(lengths)
    assert all(fmpz(p).is_prime() for p in lengths)
    assert {p for p in lengths if p % 3 == 1} == {61}
    assert all((n-1) % 6 in (0, 4) and n-1 >= 4 for n in lengths.values())
    assert {p for p in lengths if p > CUTOFF} == {q107, PUBLISHED_523, q5, SUPPLIER}

    # The selected small triple satisfies the necessary four-large
    # abundancy interval with its actual small exponents, even before
    # using their four specific large partners.
    index = lambda p: Fraction(geometric(p, lengths[p]), p**(lengths[p]-1))
    small_index = prod(index(p) for p in lengths if p <= CUTOFF)
    assert small_index < Fraction(65, 61) < small_index * Fraction(CUTOFF, CUTOFF-1)**4

    v = prod(p**(n-1) for p, n in lengths.items())
    N = 5*3**2*13**2*v
    cofactor_sums = {p: geometric(p, n) for p, n in lengths.items()}
    sigma_v = prod(cofactor_sums.values())
    component_sums = {**cofactor_sums, 3: 13, 5: 6, 13: 183}
    sigma_N = prod(component_sums.values())
    assert N.bit_length() == 10233 and len(component_sums) == 12
    matched = sorted(p for p, value in component_sums.items() if (2*N) % value == 0)
    assert matched == [3, 5, 13, 61, 228731]
    assert (2*N) % prod(component_sums[p] for p in matched) == 0
    assert gcd(component_sums[23], 2*N) == PUBLISHED_523

    flags = prime_flags(CUTOFF)
    for p, n in lengths.items():
        expected = {32189: (13,), 228731: (5,), SUPPLIER: (61,)}.get(p, ())
        assert small_prime_factors(p, n, flags) == expected, p
    assert tuple(valuation(sigma_v, p) for p in (5, 13, 61)) == (1, 1, 105)
    assert valuation(cofactor_sums[SUPPLIER], 61) == 105 and SUPPLIER % 61 != 1
    assert gcd(sigma_v, 23**522) == 1 and valuation(65*v, 23) == 522
    gap = 2*N - sigma_N
    assert 4409660774*N < 10**17*gap < 4409660775*N

    print('L23=523; N has 10233 bits, 12 distinct primes, and four primes above 10^8.')
    print('The components at 3, 5, 13, 61 and 228731 divide 2N jointly.')
    print('gcd(sigma(23^522),2N) = 50213368517597.')
    print('Among cofactor sums, the only prime divisors through 10^8 are 5, 13 and 61.')
    print('Their valuations in sigma(v) are respectively 1, 1 and 105.')
    print('gcd(sigma(v),23^522) = 1, while 23^522 divides 65v exactly.')
    print('4409660774/10^17 < (2N-sigma(N))/N < 4409660775/10^17.')


if __name__ == '__main__':
    verify()
