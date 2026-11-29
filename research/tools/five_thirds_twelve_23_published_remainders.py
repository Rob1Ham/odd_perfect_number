"""Use published factors to exclude eighteen lengths once each stripped sum has at most two large primes.

This replay uses the separate cross-component gcd and prescribed-divisor
tests giving that two-prime bound on the twelve-prime, two-residue branch.
The table is from Ochem and Rao: https://www.lirmm.fr/~ochem/opn/checkfacts.txt
(base 23). All listed prime factors and their divisibilities are checked.
Python, python-flint and a C++17 compiler are required.
"""

from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_23_length_divisors import FIXED
from five_thirds_twelve_23_low_outputs import D, residuals
from five_thirds_twelve_23_valuation_supply import MAX_SMALL_PRODUCT
from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_rank_five import quadratic_signature
from five_thirds_twelve_remaining_companions import scan


PUBLISHED = {
    523: 50213368517597,
    563: 107739405757073037910997,
    641: 207693535292647174926847127,
    673: 859692476087,
    733: 3525913735678145895970281245397662000562502468859,
    769: 365298071,
    787: 1876285127,
    859: 8276727938183,
    947: 485169371845429539890753,
    1009: 302788793,
    1019: 4749886423043,
    1033: 23008492884059,
    1069: 874084308934732529,
    1129: 886639829,
    1201: 424772898997311407,
    1301: 8532932268126352543397,
    1319: 648594509,
    1399: 5054534254991537,
}


def covered_lengths():
    if not __debug__:
        raise RuntimeError('Run this verifier with assertions enabled.')
    with TemporaryDirectory() as directory:
        scanner = compile_tool(Path(directory), 'five_thirds_component_factors')
        values = residuals(scanner, 23, max(PUBLISHED), set(PUBLISHED))
        pairs = {}
        covered = set()
        for n, large in PUBLISHED.items():
            assert large > D and large % 6 == 5 and fmpz(large).is_prime()
            g = values[n]
            assert g % large == 0
            while g % large == 0:
                g //= large
            assert g > 1 and not g.is_perfect_power()
            # A composite nonpower needs at least two further prime divisors.
            if pow(fmpz(2), g-1, g) != 1:
                covered.add(n)
            else:
                # Under the two-prime bound, g must be a power of one prime.
                # The nonpower check proves that this prime must be g itself.
                assert g > D and g % 6 == 5 and g != large
                pairs[n] = large, int(g)
        assert set(pairs) == {563, 733} and len(covered) == 16
        print('Sixteen published rows force at least three distinct primes above 10^8.', flush=True)

        chars = character_moduli(prime_flags(1000), count=128)
        height = fmpz(1170*23*61*MAX_SMALL_PRODUCT)**8192
        sources = {61, *(p for pair in pairs.values() for p in pair)}
        raw = scan(scanner, sources, D, height, chars, minimum=23, excluded=(41, 47))
        for n, (a, b) in pairs.items():
            abits, bbits = (quadratic_signature(p, chars) for p in (a, b))
            span = (0, abits, bbits, abits^bbits)
            assert len(set(span)) == 4
            groups = []
            for p in (61, a, b):
                # Taking the smallest coset representative clears the leading
                # bits of a row-reduced basis of span, a linear map over F2.
                group = {min(word^s for s in span) for _, small, word in raw[p]
                         if all(q in FIXED or (q >= 401 and q % 6 == 5) for q in small)}
                assert group and 0 not in group
                groups.append(group)
            independent_selections(*groups, [])
            covered.add(n)
            print(f'Length {n}: the two conditional primes and three independent quotient '
                  'classes require five large primes.', flush=True)
    assert covered == PUBLISHED.keys()
    return covered


if __name__ == '__main__':
    print('Covered lengths:', *sorted(covered_lengths()))
