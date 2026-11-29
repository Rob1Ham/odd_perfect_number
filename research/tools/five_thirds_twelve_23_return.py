"""Test whether a large supplier of 23 can itself divide the component sum at 23.

For a prime component length L, two different large primes forced by the 23
and 61 components have 23-adic lifts at most 2 and 3, respectively. Thus
some large supplier has lift at least ceil((L-1-37)/2). Test all ten possible
residue classes of this supplier for *integer divisors* of Phi_L(23).

The divisor test specializes the residue-class problem studied by Lenstra.
Both factors are represented by their least positive residues plus multiples
of the modulus. The positive quotient variables lie in a small box. An
extended Euclidean step gives an exactly checkable interval for a linear
form, followed, when necessary, by an integer quadratic. No factoring of the
component sum or probabilistic assumptions are required.
"""
from math import gcd, isqrt
from random import Random

from flint import fmpz

from five_thirds_twelve_23_prime_candidates import candidates
from five_thirds_twelve_23_valuation_supply import nontrivial_roots


def divisors_in_class(n, modulus, residue, inverse):
    """Return all positive divisors of n congruent to residue modulo modulus."""
    assert n > 0 and 0 < residue < modulus and inverse*residue % modulus == 1 and gcd(n, modulus) == 1
    other = n*inverse % modulus
    assert other > 0
    found = set()
    if n % residue == 0:
        found.add(residue)
    if n % other == 0:
        found.add(n//other)

    # Write d=residue+m*x and n/d=other+m*y. When x,y>=1 their
    # product is <= n/m^2, so *each* variable lies in [1,bound].
    bound = n//modulus**2
    if bound == 0:
        return found
    slope = other*inverse % modulus
    offset = ((n-residue*other)//modulus)*inverse % modulus
    # a = b*slope (mod m), so a*x+b*y = b*offset (mod m).
    a_prev, b_prev = modulus, 0
    a, b = slope, 1
    # The slope is a unit, so Euclid reaches 1 before it could reach 0.
    while a > max(1, modulus//(2**32*bound)):
        quotient, rem = divmod(a_prev, a)
        a_prev, a = a, rem
        b_prev, b = b, b_prev - quotient*b
    low = a + min(b, b*bound)
    high = a*bound + max(b, b*bound)
    first = low + (b*offset-low) % modulus
    for level in range(int(first), int(high)+1, int(modulus)):
        # Substitute b*y=level-a*x into (r+m*x)(other+m*y)=n.
        lead = -a*modulus**2
        mid = modulus*(modulus*level + b*other - a*residue)
        const = residue*(modulus*level + b*other) - b*n
        discriminant = mid**2 - 4*lead*const
        if discriminant < 0:
            continue
        root = fmpz(isqrt(discriminant))
        if root**2 != discriminant:
            continue
        for sign in (-1, 1):
            x, rest = divmod(-mid + sign*root, 2*lead)
            if rest == 0 and 1 <= x <= bound:
                d = residue+modulus*x
                if n % d == 0:
                    found.add(d)
    assert all(n % d == 0 and d % modulus == residue for d in found)
    return found


def controls():
    rng = Random(23061)
    for modulus in (23, 529, 1000003):
        for x, y in ((0, 4), (3, 0), (3, 4), (1, 1), (0, 0)):
            for _ in range(6):
                residue = rng.randrange(1, modulus)
                while gcd(residue, modulus) != 1:
                    residue = rng.randrange(1, modulus)
                other = rng.randrange(1, modulus)
                while gcd(other, modulus) != 1:
                    other = rng.randrange(1, modulus)
                n = (modulus*x+residue)*(modulus*y+other)
                limit = isqrt(n)
                expected = {d for d in range(residue, limit+1, modulus) if n % d == 0}
                other_residue = n*pow(residue,-1,modulus) % modulus
                expected.update(n//d for d in range(other_residue, limit+1, modulus) if n % d == 0)
                assert divisors_in_class(fmpz(n),fmpz(modulus),fmpz(residue),pow(residue,-1,modulus)) == expected


def check_returns(lengths):
    lengths = list(lengths)
    def precision(ell):
        return (ell-37)//2  # ceil((ell-1-37)/2) for odd ell
    largest = precision(max(lengths))
    modulus = fmpz(23)**largest
    roots = [(r, pow(r, -1, modulus)) for r in nontrivial_roots(largest)]
    hits = {}
    for ell in lengths:
        m = fmpz(23)**precision(ell)
        value = (fmpz(23)**ell-1)//22
        row = set()
        for r, inverse in roots:
            row.update(divisors_in_class(value, m, r % m, inverse % m))
        if row:
            hits[ell] = sorted(row)
    return hits


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    controls()
    lengths = candidates()
    hits = check_returns(lengths)
    assert not hits, f'Lengths admitting a returning divisor: {list(hits)}'
    print(f'All {len(lengths)} component sums at 23 exclude a returning supplier at the required lift.')
