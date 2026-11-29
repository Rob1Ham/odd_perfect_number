"""A deficient thirteen-prime candidate with a common supplier of 23 and 61.

Use N = 5*3^2*13^2*v and exponent length 31 at 23. The two primes in
Phi_31(23) are the published pair in five_thirds_twelve_23_lengths.py.
The other initial primes come from five_thirds_twelve_523_construction.py.
A prime of length 55 contributes both required incoming valuations to v.
Changing exponents alone cannot produce a witness on the same ten bases:
the only possible supplier of 13, base 32189, forces a forbidden prime.
Run with Python 3 and python-flint.
"""

from math import gcd, prod

from flint import fmpz

from five_thirds_twelve_523_construction import (
    CUTOFF, SUPPLIER, geometric, valuation,
)


def dual_supplier():
    m23, m61 = 23**31, 61**106
    residue23 = pow(2, 23**29, m23)
    combined = residue23 + m23*((SUPPLIER-residue23)*pow(m23, -1, m61) % m61)
    modulus = m23*m61
    power_of_two = 2**799
    offset = (combined-1)*pow(power_of_two, -1, modulus) % modulus
    t = 1 + power_of_two*(offset + 54933*modulus)
    assert t.bit_length() == 1584 and t % 6 == 5
    assert t % m23 == residue23 and t % m61 == SUPPLIER % m61
    for prime, order, lift in ((23, 11, 30), (61, 5, 105)):
        assert t % prime != 1 and valuation(t**order-1, prime) == lift

    # Every prime divisor of t has the full 2-part of t-1 in the
    # order of 3 modulo that prime, and thus exceeds sqrt(t).
    assert (t-1) % power_of_two == 0 and power_of_two**2 > t
    assert pow(fmpz(3), (t-1)//2, fmpz(t)) == t-1
    return t


def verify():
    if not __debug__:
        raise RuntimeError('Run this verifier with assertions enabled.')
    t = dual_supplier()
    a, b = 40888990028603, 1817748739889319695512796411
    q = geometric(61, 107)
    old = 547434305176305182261
    assert geometric(23, 31) == a*b and geometric(228731, 5) == 5*old

    lengths = {23: 31, 61: 107, 401: 17, 32189: 13, 228731: 5,
               a: 5, b: 61, q: 137, old: 7, t: 55}
    assert len(lengths) == 10 and {3, 5, 13}.isdisjoint(lengths)
    assert all(fmpz(p).is_prime() for p in lengths if p != t)
    assert {p for p in lengths if p % 3 == 1} == {61}
    assert {p for p in lengths if p > CUTOFF} == {a, b, q, old, t}
    assert all(n-1 >= 4 and (n-1) % 6 in (0, 4) for n in lengths.values())
    v = prod(p**(n-1) for p, n in lengths.items())
    N = 5*3**2*13**2*v
    assert N.bit_length() == 178211
    assert all(p**(2*(n-1)) <= 65*v for p, n in lengths.items())
    assert 1300*v <= (1300*23*61*401*32189*228731)**32768

    sums = {p: geometric(p, n) for p, n in lengths.items()}
    # Each prime persists whenever the indicated prime index divides the
    # length, even when the remaining support or exponents are changed.
    forbidden = {401: 1431667411, 32189: 1785855179264911}
    for base, prime in forbidden.items():
        assert prime > CUTOFF and fmpz(prime).is_prime() and prime % 3 == 1
        assert sums[base] % prime == 0 and gcd(prime, 65*v) == 1
    # For each unit base, the geometric-sum recurrence returns to zero at
    # length 156. Thus this checks all lengths congruent to 1 or 5 mod 6.
    # The balance 61*sigma(v)=65*v requires at least one incoming copy of 13.
    for residue in range(1, 13):
        value = 0
        for length in range(1, 157):
            value = (residue*value + 1) % 13
            if length % 6 in (1, 5):
                assert (value == 0) == (residue == 1 and length % 13 == 0)
        assert value == 0
    assert {p for p in lengths if p % 13 == 1} == {32189}
    sigma_v = prod(sums.values())
    for p, total in ((5, 1), (13, 1), (23, 30), (61, 106)):
        assert valuation(61*sigma_v, p) == valuation(65*v, p) == total
    actual = {3: 13, 5: 6, 13: 183, **sums}
    matched = sorted(p for p, value in actual.items() if (2*N) % value == 0)
    assert matched == [3, 5, 13, 23, 61, 228731]
    assert (2*N) % prod(actual[p] for p in matched) == 0
    partial = {p: gcd(value, 2*N) for p, value in actual.items() if p not in matched}
    assert partial == {401: 1, 32189: 13, a: 1, b: 1, q: 1, old: 1, t: 23**30*61**105}
    # This squarefree product detects every prime through the cutoff, including
    # composite-length cyclotomic outputs and factors of the base minus one.
    primorial = fmpz.primorial_ui(CUTOFF)
    expected = {32189: 13, 228731: 5, t: 23*61}
    assert all(primorial.gcd(value) == expected.get(p, 1) for p, value in sums.items())
    gap = 2*N - prod(actual.values())
    assert 4409659865*N < 10**17*gap < 4409659866*N
    print('N has 178211 bits and thirteen primes. Six complete component sums jointly divide 2N.')
    print('The same prime supplies 30 copies of 23 and 105 of 61, and their product accounts '
          'for its entire component gcd with 2N.')
    print('The only prime divisors up to 10^8 in all ten cofactor sums are 5, 13, 23 and 61.')
    print('The components at 401 and 32189 contain forbidden primes 1431667411 and '
          '1785855179264911, respectively.')
    print('At all permitted exponents on this support only 32189 can supply 13, '
          'which necessarily introduces its forbidden prime.')
    print('The relative deficiency is between 4409659865/10^17 and 4409659866/10^17.')


if __name__ == '__main__':
    verify()
