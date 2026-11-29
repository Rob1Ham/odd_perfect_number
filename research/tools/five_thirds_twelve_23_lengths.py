"""Large-prime requirements for the two smallest surviving lengths at 23.

With at most twelve primes in the original two-residue family the cofactor
v has at most nine. If 31 or 37 divides the length at 23, its short component
is the product of two explicit large primes. Projecting their square classes
to zero tests whether three other selected sources need three further primes.
"""
from fractions import Fraction
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_rank_five import quadratic_signature
from five_thirds_twelve_remaining_companions import scan


PAIRS = {31: (40888990028603, 1817748739889319695512796411),
         37: (1925658337781, 5713839242138307627889538424597962861)}
D = 10**8


def verify_mixed_index():
    """Multiples of 31*37 force six distinct residual primes above D."""
    ell, r = sorted(PAIRS)
    index = ell * r
    first = (23**ell-1)//22
    second = (23**r-1)//22
    mixed, rem = divmod((23**index-1)//22, first*second)
    assert rem == 0 and gcd(mixed, first*second) == 1
    outputs = [p for pair in PAIRS.values() for p in pair]
    assert len(set(outputs)) == 4 and min(outputs) > D
    assert first == prod(PAIRS[ell]) and second == prod(PAIRS[r])
    assert all(fmpz(p).is_prime() for p in outputs)
    # Phi_{ell*r}(23) can only have prime factors of exact order ell*r
    # or primes dividing the index. The latter and 2 are tested directly.
    assert gcd(mixed, 2*index) == 1
    flags = prime_flags(D)
    assert all(mixed % q for q in range(2*index+1, D+1, 2*index) if flags[q])
    # All remaining prime divisors in the cofactor are 2 mod 3. One
    # such prime alone would need an even exponent, making mixed square.
    assert mixed % 3 == 1 and not fmpz(mixed).is_square()
    # Reserve 23, 61 and six primes above D. At most one other prime,
    # at least 401, contributes to the cofactor's limiting abundancy.
    H = lambda p: Fraction(p, p-1)
    assert H(23)*H(61)*H(401)*H(D)**6 < Fraction(65, 61)
    print(f'Length multiple of {index} needs six distinct primes above {D}; '
          'at most twelve distinct primes in 5d excludes it.', flush=True)


def other_small_indices():
    """Apply the published component factors and a two-base height bound."""
    for ell, q in ((41, 83), (43, 173), (47, 1612759), (53, 107)):
        assert fmpz(ell).is_prime() and fmpz(q).is_prime()
        assert q not in (5, 13, 23, 61) and (q < 401 or q % 3 == 1)
        assert (23**ell - 1) // 22 % q == 0
    # For t <= 9, the distinct opening labels 23,61 leave at most 16
    # doublings. The exact component-square bound is 18*23^(2*e) <= 1170*v.
    # See FiveThirdsRankHeightBound and FiveThirdsTwelveFixedHeight.
    height = fmpz(1170*23*61)**65536
    assert 18*fmpz(23)**(2*149560) <= height < 18*fmpz(23)**(2*149561)
    assert 149561 < 59**3
    print('Together with the five-large exclusion, all prime divisors of the length '
          'at 23 are at least 59 and the length is at most 149561. '
          'It has at most two prime factors counted with multiplicity.', flush=True)


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    verify_mixed_index()
    chars = character_moduli(prime_flags(1000), count=128)
    with TemporaryDirectory() as tmp:
        scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
        for ell, (a,b) in PAIRS.items():
            assert a != b and min(a,b)>D and all(fmpz(p).is_prime() for p in (a,b))
            assert a*b == (23**ell-1)//22
            # With at most two other large primes, open 23,61,a,b and up to
            # three further small labels. At least t-2 openings suffice.
            height = fmpz(1170*23*61*a*b*D**3)**2048
            raw = scan(scanner, (61,a,b), D, height, chars, minimum=23, excluded=())
            va, vb = (quadratic_signature(q, chars) for q in (a,b))
            coset = (0,va,vb,va^vb)
            assert len(set(coset)) == 4
            # A linear complement obtained by clearing the two pivot bits.
            basis = []
            for w in (va,vb):
                for t in basis:
                    w = min(w, w^t)
                assert w
                basis.append(w)
                basis.sort(reverse=True)

            def project(w):
                for t in basis:
                    w = min(w, w^t)
                return w

            assert all(project(t)==0 for t in coset)
            groups = []
            for p in (61,a,b):
                selected = [(n,small,v) for n,small,v in raw[p]
                            if all(q in (5,13,23,61) or q>=401 for q in small)]
                smooth = [(n,qs) for n,qs,v in selected if not v]
                assert not smooth,(ell,p,smooth)
                group = {project(v) for _,_,v in selected}
                assert group and 0 not in group,(ell,p,'zero quotient class')
                groups.append(group)
            independent_selections(*groups, [])
            print(f'Length multiple of {ell}: three independent quotient classes at 61 and '
                  f'both forced divisors require at least five primes above {D}.', flush=True)


if __name__ == '__main__':
    verify()
    other_small_indices()
