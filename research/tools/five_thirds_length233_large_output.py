"""Bound two outputs different from the chosen supplier at prime length 233.

Assume cofactor index 65/61 and at most eight prime bases, including 61^232,
the fifth-root supplier p>10^32, and distinct prime divisors q<r of
G=(61^233-1)/60 different from p. The separate progression-product gcd
certificate supplies the lower bound q>500363689985. All other bases are
5 modulo 6 with exponent at least four, congruent to zero or four modulo six.
The test runs every possible number of other bases from zero through four.

Short replay (Python standard library):
  python3 research/tools/five_thirds_length233_large_output.py
Full replay (also recertify the prime floor, requires python-flint):
  python3 research/tools/five_thirds_length233_large_output.py --check-gcd
"""

from argparse import ArgumentParser
from functools import cache
from math import ceil, floor, gcd, isqrt

from five_thirds_length233 import power_roots
from five_thirds_three_large import index, limit, prime


FLOOR = 500_363_689_985
SUPPLIER_FLOOR = 10**32
SCALE = 10**41
TARGET = 65*SCALE


def ceil_div(a, b):
    return (a+b-1)//b


def multiply_up(a, b):
    return ceil_div(a*b, SCALE)


@cache
def bands(p):
    result = []
    e = 4
    while True:
        denominator = (p-1)*p**e
        numerator = SCALE*(p**(e+1)-1)
        if denominator > 10**32:
            # I(p,e) increases towards H(p). The tail width is below 10^-32.
            return tuple(result + [(numerator//denominator, ceil_div(SCALE*p, p-1))])
        result.append((numerator//denominator, ceil_div(numerator, denominator)))
        e += 2 if e%6 == 4 else 4


def check_length_233_large_output(is_prime=prime):
    """Return the cap on every other base, terminal visits and distinct q candidates."""
    base = index(61, 232)*SCALE
    lower = floor(base)
    supplier_cap = ceil(limit(SUPPLIER_FLOOR)*SCALE)
    upper = multiply_up(ceil(base), supplier_cap)
    small_cap = ceil(limit(FLOOR)*SCALE)
    maximum_base = 0
    terminal_visits = 0
    tested = set()

    def visit(left, first, low, high, large_r):
        nonlocal maximum_base, terminal_visits
        if not left and large_r:
            terminal_visits += 1
        if 61*low >= TARGET:
            return
        # The high argument already includes r and the supplier. The
        # extra cap accounts for the still-unknown q, which exceeds FLOOR.
        high_all = multiply_up(high, small_cap)
        if 61*high_all >= TARGET:
            if left:
                raise ArithmeticError(f'Unbounded next base above {first} with {left} slots')
            if not large_r:
                return
            if 61*high >= TARGET:
                raise ArithmeticError('No finite upper endpoint for the anonymous output')
            # 1+1/q <= I(q,e) < q/(q-1), with both endpoints rounded outwards.
            a = max(FLOOR+1, ceil_div(61*low, TARGET-61*low))
            b = TARGET//(TARGET-61*high)
            a += (467-a)%1398
            for q in range(a, b+1, 1398):
                if q not in tested:
                    if pow(61, 233, q) == 1:
                        raise ArithmeticError(f'Unresolved order-233 candidate {q}')
                    tested.add(q)
            return
        if not left:
            return
        # Each free base is at least first. The target and Bernoulli's
        # inequality bound the smallest of the remaining bases from above.
        a = max(first, ceil_div(61*low, TARGET-61*low))
        b = left*TARGET//(TARGET-61*high_all)
        if a > b:
            return
        if not large_r:
            maximum_base = max(maximum_base, b)
            if left == 1:
                return
        for s in range(a+(5-a)%6, b+1, 6):
            if is_prime(s):
                for l, u in bands(s):
                    visit(left-1, s+1, low*l//SCALE, multiply_up(high, u), large_r)

    for free in range(5):
        # First reserve q,r>FLOOR. The fourth free base need only be bounded.
        visit(free, 5, lower, multiply_up(upper, small_cap), False)
        # Then test r>=10^32 while q still need only exceed FLOOR.
        visit(free, 5, lower, multiply_up(upper, supplier_cap), True)
    if maximum_base >= FLOOR:
        raise ArithmeticError(f'Free-base upper bound {maximum_base} reaches the certified floor')
    return maximum_base, terminal_visits, len(tested)


def check_bounded_supplier():
    """Check the lift and square-root calculation once r<10^32 is known."""
    # At most two bases exceed 10^17. The mandatory supplier is one, so
    # q<r implies q<=10^17. The other four bases lie below FLOOR.
    # The nonidentity fifth roots at heights 10 and 18 exclude these
    # five bases and r, respectively. Shorter supports only reduce demand
    # supplied by bases other than p (or by their component lengths).
    assert min(x for x in power_roots(5, 1, 10) if x != 1) > 10**17
    modulus = 61**18
    # The least positive representative in the required class 5 modulo 6
    # may exceed the least unqualified representative; modulus = 1 mod 6.
    assert modulus % 6 == 1
    assert min(x + modulus*((5-x)%6) for x in power_roots(5, 1, 18) if x != 1) > 10**32
    height = 232-1 - 5*9 - 17 - 7*7
    assert height == 120
    output = (61**233-1)//60
    root = isqrt(output)
    modulus = 61**height
    for x in power_roots(5, 1, height):
        first = modulus+1 if x == 1 else x
        complement = output*pow(x, -1, modulus)%modulus
        assert first > root and complement > root
    return height


def exponent_pairs():
    """Necessary multiplicities if G has only the two bounded prime divisors q<r."""
    output = (61**233-1)//60
    # q and r exceed FLOOR, q <= 10^17, and r < 10^32.
    # G is not a proper power and G = 2 mod 3, whereas both primes = 2 mod 3.
    assert FLOOR**36 > output and output % 3 == 2
    return [(a, b) for a in range(1, 36) for b in range(1, 36-a)
            if gcd(a, b) == 1 and (a+b) % 2 == 1 and
            FLOOR**(a+b) < output < 10**(17*a+32*b)]


def progression_product_gcd(length, block_size):
    """Gcd of Φ_length(61) with all 1+2*length*k for 1 <= k <= block_size².

    Multiply one block into a polynomial and evaluate it at the translations
    for all blocks. All polynomial operations are modulo the geometric sum.
    """
    from flint import fmpz_mod_poly_ctx

    if length < 2 or block_size < 1 or block_size & (block_size-1):
        raise ValueError('Expected length >= 2 and a power-of-two block size.')
    output = (61**length-1)//60
    ring = fmpz_mod_poly_ctx(output)
    step = 2*length
    polys = [ring([1+step*i, 1]) for i in range(1, block_size+1)]
    while len(polys)>1:
        polys = [polys[i]*polys[i+1] for i in range(0, len(polys), 2)]
    values = polys[0].multipoint_evaluate([step*block_size*j for j in range(block_size)])
    product = 1
    for value in values:
        product = product*int(value)%output
    return gcd(output, product)


def check_prime_floor():
    """Certify the floor used by the interval pass, with a positive-factor control."""
    assert progression_product_gcd(191, 64) == 6113
    block_size = 32768
    assert 1+2*233*block_size**2 == FLOOR
    assert progression_product_gcd(233, block_size) == 1
    return FLOOR


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to retain the arithmetic assertions.')
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--check-gcd', action='store_true',
                        help='recompute the progression-product floor with python-flint')
    if parser.parse_args().check_gcd:
        print(f'Certified no order-233 output through {check_prime_floor()}.', flush=True)
    maximum, states, candidates = check_length_233_large_output()
    height = check_bounded_supplier()
    pairs = exponent_pairs()
    assert len(pairs) == 194 and {a+b for a, b in pairs} == set(range(15, 36, 2))
    print(f'Every other base is at most {maximum}.')
    print(f'Excluded r >= 10^32 in {states} terminal states with {candidates} distinct order tests.')
    print(f'{len(pairs)} possible ordered pairs of multiplicities remain.')
    print(f'The remaining supplier lifts to height {height} and cannot divide the geometric sum.')
