"""Test two changes of the 13-supplier and the length at 401.

Both y give complete factorizations of Phi_13(y) using two different large
ordinary primes. In a two-residue cofactor v, assume that 23, 61, 228731,
and y divide v and that their component lengths are divisible by 31, 107,
5, and 13, respectively. These components force ten different cofactor
primes. One additional prime cannot attain the necessary index 65/61.
Thus the original number 5d would need at least fifteen distinct primes.

The two tabulated factors at index 73 of base 401 are from Ochem--Rao,
https://www.lirmm.fr/~ochem/opn/checkfacts.txt. The verifier computes and
checks the remaining prime. Use Python 3 with python-flint.
"""

from fractions import Fraction
from math import prod

from flint import fmpz

from five_thirds_thirteen_31_construction import dual_supplier
from five_thirds_twelve_523_construction import geometric, valuation


REPLACEMENTS = {
    31721: (472541524203327317831, 168963462349106766864200621507591),
    32969: (40281933422851199, 3149407139935461323753990251230294863),
}


def verify():
    if not __debug__:
        raise RuntimeError('Run this verifier with assertions enabled.')
    target = Fraction(65, 61)
    a, b = 40888990028603, 1817748739889319695512796411
    q = geometric(61, 107)
    old = 547434305176305182261
    assert geometric(23, 31) == a*b and geometric(228731, 5) == 5*old

    published = (74953253595173,
                 194445836558787319886945524866477635637441661695097575673055124233220135161)
    forbidden, rem = divmod(geometric(401, 73), prod(published))
    assert rem == 0 and all(fmpz(p).is_prime() and p % 6 == 5 for p in published)
    assert fmpz(forbidden).is_prime() and forbidden % 3 == 1 and forbidden > 10**8

    t = dual_supplier()
    for y, (first, second) in REPLACEMENTS.items():
        assert y % 6 == 5 and y % 13 == 1
        assert geometric(y, 13) == 13*first*second
        assert all(p > 10**8 and p % 6 == 5 for p in (first, second))
        forced = {23, 61, y, 228731, a, b, q, old, first, second}
        assert len(forced) == 10 and all(fmpz(p).is_prime() for p in forced)
        assert all(p > 13 for p in forced)
        # All prime divisors of these geometric sums, except 5 and 13, must
        # divide v by 61*sigma(v)=65*v. Each actual exponent is at least four.
        lower = prod(Fraction(geometric(p, 5), p**4) for p in forced)
        upper = prod(Fraction(p, p-1) for p in forced)
        assert upper < target
        if y == 31721:
            assert lower*Fraction(geometric(401, 5), 401**4) > target
            assert upper*Fraction(402, 401) < target
        else:
            assert upper*Fraction(401, 400) < target

        # A direct construction trial keeps the original dual supplier and
        # changes both the length at 401 and the proposed 13-supplier.
        lengths = {23: 31, 61: 107, 401: 73, y: 13, 228731: 5,
                   a: 5, b: 61, q: 137, old: 7, t: 55}
        v = prod(p**(n-1) for p, n in lengths.items())
        N = 5*3**2*13**2*v
        sums = {p: geometric(p, n) for p, n in lengths.items()}
        sigma_v = prod(sums.values())
        for p, total in ((5, 1), (13, 1), (23, 30), (61, 106)):
            assert valuation(61*sigma_v, p) == valuation(65*v, p) == total
        actual = {3: 13, 5: 6, 13: 183, **sums}
        matched = sorted(p for p, value in actual.items() if 2*N % value == 0)
        assert matched == [3, 5, 13, 23, 61, 228731]
        assert 2*N % prod(actual[p] for p in matched) == 0
        assert {first, second, forbidden}.isdisjoint(lengths)
        scaled_gap = 10**17*(2*N-prod(actual.values())) // N
        assert scaled_gap == {31721: -87262017014, 32969: 151412085986}[y]
        print(f'y={y}, N has {N.bit_length()} bits, floor of relative deficiency times 10^17 = {scaled_gap}.')
    print('Either set of four indicated length divisors requires at least fifteen distinct primes in 5d.')
    print(f'The alternative index at 401 forces the forbidden prime {forbidden}.')


if __name__ == '__main__':
    verify()
