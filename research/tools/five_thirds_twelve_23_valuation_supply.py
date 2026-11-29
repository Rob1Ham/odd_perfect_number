"""Bound the 23-adic supply in a twelve-prime two-residue cofactor with four large primes.

Here v contains 23, 61, three other primes at most 10^8 and four larger primes.
For e = v_23(v), the balance 61*sigma(v)=65*v requires exactly e copies of 23
from other components. The odd component lengths allow orders 1 and 11 modulo
23. At order 11, lifting the exponent gives v_23(p^11-1)+v_23(L_p) when
11 divides L_p. At order 1 the contribution is just v_23(L_p).
"""
from flint import fmpz

from five_thirds_twelve_pairs import component_cap


P = 23
LARGE = 10**8
MAX_SMALL_PRODUCT = 1131982775481881


def nontrivial_roots(precision):
    """All ten nonidentity solutions of x^11 = 1 modulo 23^precision."""
    residues = [fmpz(x) for x in range(2, P) if pow(x, 11, P) == 1]
    assert len(residues) == 10
    known = 1
    while known < precision:
        target = min(2*known, precision)
        modulus = fmpz(P)**target
        # Hensel uniqueness holds because 11*x^10 is a unit at every root.
        residues = [(r - (pow(r,11,modulus)-1)*pow(11*pow(r,10,modulus),-1,modulus)) % modulus
                    for r in residues]
        known = target
    assert len({int(r % P) for r in residues}) == 10
    assert all(r % P != 1 and pow(r, 11, fmpz(P)**precision) == 1 for r in residues)
    return residues


def longest_zero_run(value, precision):
    """Read exactly precision base-23 digits starting at the units position."""
    longest = consecutive = 0
    for start in range(0, precision, 16):
        width = min(16, precision - start)
        value, chunk = divmod(value, P**width)
        for _ in range(width):
            chunk, digit = divmod(chunk, P)
            consecutive = 0 if digit else consecutive + 1
            longest = max(longest, consecutive)
    assert value == 0
    return longest


def supply_bound():
    height = fmpz(1170 * 23 * 61 * MAX_SMALL_PRODUCT)**8192
    assert [k for k in range(1, 23) if pow(61, k, P) == 1] == [22]
    assert min(nontrivial_roots(7)) == 571782680 > LARGE
    # At small sources, v_23(L_p) <= 3. If 11 | L_p it is <= 2.
    assert component_cap(height, 23) == 63976 < 11*P**3
    assert 63976 < P**4
    # At each of the four large sources v_23(L_p) <= 2.
    assert component_cap(height, LARGE) == 10890 < P**3
    # Three small sources contribute at most 6+2 each; 61 contributes
    # nothing. Remove at most two length copies per large source.
    allowance = 3*(6+2) + 4*2
    assert allowance == 32

    precision = 6399
    roots = nontrivial_roots(precision)
    # An order-11 supplier has exponent at least 10. Its exact component
    # bound 18*p^(2*e_p) <= height rules out every lift this high.
    assert 18*min(roots)**20 > height
    penalty = 1+max(longest_zero_run(r, precision) for r in roots)
    assert penalty == 4
    # Reducing a root to its low k digits cannot leave the leading four
    # places all zero. Thus p >= 23^(k-4) for every possible order-11
    # supplier with lift k>=4. The bound 1 suffices for smaller k.
    # Sum of the four large lifts >= e-32. At exponent >=10 per
    # contributing source their product, together with 23^e, gives
    # v >= 23^(11*e-10*(32+4*4)).
    loss = 10*(allowance+4*penalty)
    exponent_limit = 11675
    assert 1170*fmpz(P)**(11*exponent_limit-loss) <= height
    assert height < 1170*fmpz(P)**(11*(exponent_limit+1)-loss)

    # With e >= 498 the maximal lift is >= ceil((498-32)/4) = 117.
    # This applies even when some large sources contribute nothing.
    assert 4*116 < 498 - allowance
    lower = min(nontrivial_roots(117))
    assert lower > 10**155
    return loss, exponent_limit, lower


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    loss, limit, supplier = supply_bound()
    print(f'A contributing prime exceeds 10^155. The cofactor is at least '
          f'23^(11*e-{loss}), where e is the exponent at 23. The exponent '
          f'length at 23 is at most {limit+1}.')
