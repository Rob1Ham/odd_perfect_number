"""A change to the twelve-prime construction that supplies the 522 missing copies of 23.

The previous control and factor sources are in five_thirds_twelve_523_construction.py.
Replace the 21-digit prime from sigma(228731^4) by t below and set its length to 11.
Change the length at sigma(61^106) from 5 to 67. This preserves the component-square
size tests while making explicit which complete component is lost. Requires python-flint.
"""

from math import gcd, prod

from flint import fmpz

from five_thirds_twelve_523_construction import (
    CUTOFF, PUBLISHED_523, SUPPLIER, geometric, prime_flags, small_prime_factors, valuation,
)


def certified_supplier():
    modulus = 23**522
    power_of_two = 2**2420
    root = pow(2, 23**521, modulus)
    initial = (root-1) * pow(power_of_two, -1, modulus) % modulus
    t = 1 + power_of_two * (initial + 13420*modulus)
    assert root % 23 == 2 and t % modulus == root and t % 6 == 5
    assert valuation(t**11 - 1, 23) == 522
    # For any prime p|t, this certificate forces the order of 3 mod p
    # to carry the full 2-part of t-1. Then p ≥ 2^2420+1 > sqrt(t).
    # No composite t has this property for every prime divisor.
    assert (t-1) % power_of_two == 0 and power_of_two**2 > t
    assert pow(fmpz(3), (t-1)//2, fmpz(t)) == t-1
    assert t.bit_length() == 4796
    return t


def verify():
    if not __debug__:
        raise RuntimeError('Run this verifier with assertions enabled.')
    t = certified_supplier()
    q = geometric(61, 107)
    old = geometric(228731, 5)//5
    assert old == 547434305176305182261 and fmpz(old).is_prime()
    lengths = {23: 523, 61: 107, 401: 17, 32189: 13, 228731: 5,
               q: 67, PUBLISHED_523: 31, SUPPLIER: 5, t: 11}
    assert len(lengths) == 9 and {3, 5, 13, old}.isdisjoint(lengths)
    assert all(fmpz(p).is_prime() for p in lengths if p != t)
    assert {p for p in lengths if p % 3 == 1} == {61}
    assert {p for p in lengths if p > CUTOFF} == {q, PUBLISHED_523, SUPPLIER, t}
    assert all((n-1) % 6 in (0, 4) and n-1 >= 4 for n in lengths.values())
    v = prod(p**(n-1) for p, n in lengths.items())
    N = 5*3**2*13**2*v
    assert N.bit_length() == 96748
    assert all(p**(2*(n-1)) <= 65*v for p, n in lengths.items())
    assert 1170*v <= (1170*23*61*401*32189*228731)**8192

    cofactor_sums = {p: geometric(p, n) for p, n in lengths.items()}
    sigma_v = prod(cofactor_sums.values())
    actual = {**cofactor_sums, 3: 13, 5: 6, 13: 183}
    matched = sorted(p for p, x in actual.items() if (2*N) % x == 0)
    assert matched == [3, 5, 13, 61] and (2*N) % prod(actual[p] for p in matched) == 0
    assert gcd(actual[23], 2*N) == PUBLISHED_523
    assert gcd(actual[228731], 2*N) == 5 and actual[228731] == 5*old

    flags = prime_flags(CUTOFF)
    for p, n in lengths.items():
        expected = {32189: (13,), 228731: (5,), SUPPLIER: (61,), t: (23,)}.get(p, ())
        assert small_prime_factors(p, n, flags) == expected
    for p, total in ((5, 1), (13, 1), (23, 522), (61, 106)):
        assert valuation(61*sigma_v, p) == valuation(65*v, p) == total
    gap = 2*N - prod(actual.values())
    assert 4409660774*N < 10**17*gap < 4409660775*N
    print('The 4796-bit replacement prime supplies exactly 522 copies of 23.')
    print('The two sides of the cofactor balance have valuations 1, 1, 522 and 106 at 5, 13, 23 and 61.')
    print('N has 96748 bits and twelve primes, four above 10^8; its components at 3, 5, 13 and 61 divide 2N jointly.')
    print('gcd(sigma(228731^4),2N)=5; its missing prime is 547434305176305182261.')
    print('gcd(sigma(23^522),2N)=50213368517597. The relative deficiency remains between '
          '4409660774/10^17 and 4409660775/10^17.')


if __name__ == '__main__':
    verify()
