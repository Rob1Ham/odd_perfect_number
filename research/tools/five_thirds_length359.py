"""Exclude prime length 359 at 61 in the two-residue, eleven-prime branch.

The cofactor has index 65/61 and at most eight prime bases. Reserve 61,
its known output 719, and the chosen fifth-root supplier p>10^32.
Two more outputs different from p are forced, leaving zero to three other
bases. All the surviving supports require a forbidden component at 23.

Run with the Python standard library:
  python3 research/tools/five_thirds_length359.py
"""

from functools import cache
from math import ceil, floor, gcd, isqrt, prod

from five_thirds_length233 import power_roots
from five_thirds_length233_exclusion import check_component_at_23
from five_thirds_length233_supports import SCALE, TARGET, ceil_div, exponent_bands, multiply_up, strip_factors
from five_thirds_prime_outputs import primes_through
from five_thirds_residual_intervals import stripped_output
from five_thirds_three_large import index, limit, prime


LENGTH = 359
KNOWN = 719
FLOOR = 10**9
OUTPUT = (61**LENGTH-1)//60


def check_residual_factors():
    """Prove that the stripped output has two distinct prime divisors above FLOOR."""
    assert prime(LENGTH) and prime(KNOWN) and OUTPUT % KNOWN == 0
    remaining = stripped_output(LENGTH, [KNOWN])
    assert remaining > 2 and pow(2, remaining-1, remaining) != 1
    # Every proper power is a power of prime exponent. An integral root
    # must lie between these binary bounds, including the lower endpoint.
    bits = remaining.bit_length()
    for exponent in primes_through(bits):
        lower = 1 << ((bits-1)//exponent)
        upper = 1 << ((bits+exponent-1)//exponent)
        while upper-lower > 1:
            middle = (lower+upper)//2
            if middle**exponent <= remaining:
                lower = middle
            else:
                upper = middle
        assert lower**exponent < remaining < upper**exponent

    # Each prime divisor of Φ_359(61) has order 359: a divisor of 60
    # would have to divide 359, which is coprime to 60. The order forces
    # the divisor into 1+718*k. Multiplying composites too is harmless.
    last = (FLOOR-1)//(2*LENGTH)
    residue = 1
    for first in range(1, last+1, 128):
        stop = min(first+128, last+1)
        block = range(1+2*LENGTH*first, 1+2*LENGTH*stop, 2*LENGTH)
        residue = residue*prod(block)%remaining
    assert gcd(residue, remaining) == 1
    return remaining


def check_two_other_outputs(remaining):
    """The chosen supplier cannot be one of only two distinct factors of R."""
    assert pow(remaining, 60, 61**2) != 1
    # Suppose R=p^a q^b. The supplier satisfies p^5=1 mod 61^18.
    # Thus q^60 differs from 1 mod 61² and 61 does not divide b; Fermat
    # gives (q^60)^61=1 mod 61² for any unit q. Also q>FLOOR.
    assert FLOOR**70 <= remaining < FLOOR**71
    roots = [x for b in range(1, 71) if b%61
             for x in power_roots(5*b, remaining**5, 18)]
    assert min(roots) == 816103892973838977563713612537 > 10**17

    # p,q now occupy both slots above 10^17. Five other possible bases
    # besides 61 contribute at most nine nonidentity fifth-root copies each.
    # q supplies at most one; seven length valuations give at most 7*7.
    assert min(x for x in power_roots(5, 1, 10) if x!=1) > 10**17
    height = (LENGTH-2)-5*9-1-7*7
    assert height == 262
    modulus = 61**height
    root = isqrt(remaining)
    for x in power_roots(5, 1, height):
        divisor = modulus+1 if x==1 else x
        complement = remaining*pow(x, -1, modulus)%modulus
        assert divisor > root and complement > root


def possible_ordinary_supports():
    """Reserve 719 and the two additional outputs; enumerate the other zero to three bases."""
    base = SCALE*index(61, LENGTH-1)
    supplier_upper = multiply_up(ceil(base), ceil(SCALE*limit(10**32)))
    one_output = ceil(SCALE*limit(FLOOR))
    two_outputs = multiply_up(one_output, one_output)
    supports = set()
    terminals = 0

    @cache
    def outside_fixed(p, e):
        divisor_sum = (p**(e+1)-1)//(p-1)
        assert divisor_sum < 10**32
        return strip_factors(divisor_sum, 65*61*OUTPUT)

    def visit(components, left, first, low, high):
        nonlocal terminals
        if 61*low >= TARGET:
            return
        cap = multiply_up(high, two_outputs)
        if 61*cap >= TARGET:
            if left:
                raise ArithmeticError(f'Unbounded index interval after {components}')
            terminals += 1
            radical = prod(p for p, _ in components)
            exact = [(p,e) for p,e in components if e>0]
            if any(strip_factors(outside_fixed(p,e), radical)!=1 for p,e in exact):
                return
            if exact:
                raise ArithmeticError(f'Unexpected exact component after closure: {components}')
            supports.add(tuple(sorted((p,-e) for p,e in components)))
            return
        if not left:
            return
        first = max(first, ceil_div(61*low, TARGET-61*low))
        last = left*TARGET//(TARGET-61*cap)
        for p in range(first+(5-first)%6, last+1, 6):
            if p!=KNOWN and prime(p):
                for lower, upper, e in exponent_bands(p):
                    visit((*components,(p,e)), left-1, p+1, low*lower//SCALE, multiply_up(high,upper))

    for lower, upper, code in exponent_bands(KNOWN):
        for free in range(4):
            visit(((KNOWN,code),), free, 5, floor(base)*lower//SCALE, multiply_up(supplier_upper,upper))
    assert terminals == 1044 and len(supports) == 6
    assert all(row[0] == (23,24) and all(p>61 for p,_ in row[1:]) for row in supports)
    return tuple(sorted(supports))


def check_length_359_exclusion():
    """Check the length-359 exclusion and return the component-23 replay counts."""
    check_two_other_outputs(check_residual_factors())
    counts = check_component_at_23(possible_ordinary_supports(), length_at_61=LENGTH)
    assert counts == (11, 1, 26659)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to retain the arithmetic checks.')
    union, orders, exponents = check_length_359_exclusion()
    print(f'Six possible ordinary supports give {union} primes and {orders} eligible order at 23.')
    print(f'All {exponents} exponents at 23 fail. Length 359 is excluded on this branch.')
