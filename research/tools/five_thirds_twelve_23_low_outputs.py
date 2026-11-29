"""Two distinct large, low-lift outputs in the twelve-prime, two-residue branch.

Assume the previous four-large result, 787 possible prime lengths at 23,
the 48797 cap at 61, and the incoming valuation bound from
five_thirds_twelve_23_valuation_supply.py. An actual length at 61 has at
least one prime divisor 5 mod 6. The C++ scanner admits a superset of all
possible such components and completely lists their prime factors up to 10^8.

The default checks all base-61 rows and closes length 523. With --all-rows,
recompute the preceding candidate list and certify the cross-product gcd
for every length. Output primes above the cutoff belong to v because a
component divides 65v. Product multiplicativity ensures a prime factor of R
with lift ≤a whenever R^11 is not 1 modulo 23^(a+1).

Requires python-flint and a C++17 compiler. The explicit 523 factor is in
the Ochem–Rao base-23 table and Brent's updated factors archive, as documented
in five_thirds_twelve_523_construction.py. Other factors do not need to be known.
"""

from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_23_valuation_supply import MAX_SMALL_PRODUCT, nontrivial_roots
from five_thirds_twelve_523_construction import PUBLISHED_523
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_pairs import component_cap


D = 10**8


def geometric(p, n):
    return (fmpz(p)**n - 1) // (p - 1)


def lift(value):
    """The exact valuation in the observed range, with explicit failure beyond it."""
    for h in range(5):
        if pow(value, 11, 23**(h+1)) != 1:
            return h
    raise AssertionError('Increase the tested precision.')


def residuals(scanner, p, cap, chosen=None):
    run = check_output([scanner, str(D), str(p), str(cap), '401'], text=True)
    data = {}
    for line in run.splitlines():
        base, n, *small = map(int, line.split())
        assert base == p and n not in data and n <= cap and fmpz(n).is_prime()
        if chosen is not None and n not in chosen:
            continue
        if p == 61 and n % 6 != 5:
            continue
        if any(q not in (5, 13, 23, 61) and (q < 401 or q % 6 != 5) for q in small):
            continue
        g = geometric(p, n)
        for q in small:
            assert fmpz(q).is_prime() and q <= D and g % q == 0
            while g % q == 0:
                g //= q
        assert g > 1 and g.gcd(23*65) == 1
        data[n] = g
    if chosen is not None:
        assert set(data) == set(chosen)
    return data


def product_tree(values):
    level = list(values)
    assert level
    while len(level) > 1:
        level = [level[i]*level[i+1] for i in range(0, len(level)-1, 2)] + (
            [level[-1]] if len(level) % 2 else [])
    return level[0]


def close_523(scanner, at_61):
    g = geometric(23, 523)
    assert residuals(scanner, 23, 523, {523})[523] == g
    q = PUBLISHED_523
    assert fmpz(q).is_prime() and q > D
    remaining, rem = divmod(g, q)
    assert rem == 0 and remaining % q != 0
    # The remaining cofactor has at least two distinct prime divisors:
    # a Fermat witness rules out a prime and a proper power is impossible.
    assert pow(fmpz(2), remaining - 1, remaining) != 1
    assert not remaining.is_perfect_power()
    assert (lift(q), lift(remaining)) == (1, 1)
    # Stronger than needed: each whole allowed geometric sum is coprime to g.
    # Compute it modulo g by first powering modulo 60*g, then dividing by 60.
    for n in at_61:
        residue = (pow(fmpz(61), n, 60*g) - 1) // 60
        assert residue.gcd(g) == 1

    # Two distinct large outputs of g have lifts ≤1. A third large prime
    # of lift ≤3 divides a 61 residual coprime to g. After subtracting the
    # three small budgets and four length valuations, the fourth prime
    # must have order 11 at 23 and lift at least 485.
    h = 522 - 3*8 - 4*2 - 1 - 1 - 3
    assert h == 485
    modulus = fmpz(23)**h
    roots = nontrivial_roots(h)
    # If a high supplier divided g, it and its complementary divisor would
    # be in these two sets of invertible residue classes. The product of
    # their least representatives would already exceed g.
    assert min(roots)**2 > g
    assert min((g*r) % modulus for r in [1, *roots])**2 > g
    # Thus the 61 output and this high supplier are different large primes
    # outside g. Its three or more distinct large factors make five slots.
    print('L23=523 excluded: three large factors in its sum and two distinct large primes outside it.')


def verify(*, all_rows=False):
    if not __debug__:
        raise RuntimeError('Run this verifier with assertions enabled.')
    height = fmpz(1170*23*61*MAX_SMALL_PRODUCT)**8192
    cap61 = component_cap(height, 61)
    assert cap61 == 48797
    with TemporaryDirectory() as work:
        scanner = compile_tool(Path(work), 'five_thirds_component_factors')
        at_61 = residuals(scanner, 61, cap61)
        profile = Counter(map(lift, at_61.values()))
        assert profile == {0: 1084, 1: 813, 2: 37, 3: 1} and lift(at_61[31541]) == 3
        print('All 1935 possible index rows at 61 force a prime above 10^8 of lift at most 3.',
              flush=True)
        close_523(scanner, at_61)
        if all_rows:
            from five_thirds_twelve_23_prime_candidates import candidates
            choices = set(candidates())
            assert len(choices) == 787
            at_23 = residuals(scanner, 23, max(choices), choices)
            assert Counter(map(lift, at_23.values())) == {0: 126, 1: 659, 2: 2}
            assert {n for n, r in at_23.items() if lift(r) == 2} == {3119, 4219}
            left = product_tree(at_23.values())
            right = list(at_61.values())
            for i in range(0, len(right), 180):
                assert left.gcd(product_tree(right[i:i+180])) == 1
            print('The product gcd is one across 787 base-23 rows and 1935 base-61 rows.')
            print('Two distinct large outputs have lifts at most 2 and 3; one of the other two '
                  'has lift at least ceil((e23-37)/2).')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--all-rows', action='store_true', help='recompute all 787 rows and the global gcd')
    verify(all_rows=parser.parse_args().all_rows)
