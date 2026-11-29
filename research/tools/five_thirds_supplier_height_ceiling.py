"""Bound lengths whose base-61 geometric sum has no prime factor through one billion.

Assume the positive two-residue 5/3 branch with at most eleven primes in
5d. The positive cofactor v has index 65/61, at most eight prime divisors,
at most three above 600 million and at most two above 10^17. Its chosen
nonidentity supplier s has 61^18 | s^5-1 and 5 | v_s(v)+1.

FiveThirdsFiftyTwoCapacity.length_le_targets_61 bounds the valuation of
every external component length by the number of identity bases modulo 61.
FiveThirdsRankHeight and FiveThirdsRankHeightBound give the two cofactor
heights used below, and the latter's component square bound applies to s.
The computation does not require the geometric sum to be composite.
"""

from dataclasses import dataclass
from functools import cache

from five_thirds_one_output_family import LOW_MODULUS, UNITS, fifth_roots, unit_choices
from five_thirds_three_large import prime


FLOOR = 10**9
MAX_LENGTH = 11057  # FiveThirdsRankHeight.five_thirds_sixty_one_exponent_le_11056


@dataclass(frozen=True)
class HeightCertificate:
    max_multiplicity: int
    least_low_root: int
    first_impossible_height: int
    max_length: int
    exponent_four_from_length: int


def _low_root_floor():
    """Bound x for x^(5b) = G^5 modulo 61^18 simultaneously over all the lengths."""
    # G=(61^n-1)/60 has the same residue at every n>=18. If 61|b,
    # x^(60b)=1 modulo 61^2, whereas G^60 differs from one there.
    modulus = LOW_MODULUS
    g = -pow(60, -1, modulus) % modulus
    assert pow(g, 60, 61**2) != 1
    principal = g * pow(UNITS[g % 61], -1, modulus) % modulus
    quotient = (61**MAX_LENGTH - 1) // 60
    max_b = 0
    while quotient >= FLOOR:
        quotient //= FLOOR
        max_b += 1

    # On principal units, raising to 5 or to b with 61∤b is invertible.
    # Over the tame part, unit_choices scans all 60 nonzero field elements.
    least = modulus
    for b in range(1, max_b + 1):
        if b % 61 == 0:
            continue
        root = pow(principal, pow(b, -1, modulus // 61), modulus)
        for unit in unit_choices(b % 60, g % 61):
            x = unit * root % modulus
            assert pow(x, 5 * b, modulus) == pow(g, 5, modulus)
            least = min(least, x)
    assert least > 10**17
    return max_b, least


@cache
def supplier_height_ceiling():
    """Give an absolute cap on n whenever every prime factor of G exceeds FLOOR."""
    max_b, least = _low_root_floor()
    # All prime factors of G divide v, by the prime-length output theorem.
    # Besides s, at most two occur (all are >10^9). At least one occurs
    # since G^60 differs from 1 mod 61². The exponent of s in G may be zero.
    #
    # With just one other q, q^(5b)=G^5 mod 61^18, hence q>10^17.
    # It also satisfies v61(q^60-1)=1. Of five further possible external
    # bases, all are <=10^17, and at most one exceeds 600 million.
    #
    # With two others q,r, if either has fifth lift >=18 it exceeds 10^17.
    # The identity residue starts at 1+61^18, and the nonidentity roots
    # already exceed 10^17 at height ten. The other would satisfy the same
    # low-root equation and exceed 10^17 as well. The three bases q,r,s
    # cannot all exceed 10^17. Thus q,r each have fifth valuation <=17.
    # Since G^60 differs from one mod 61², at least one has valuation <=1.
    # All four remaining bases are <=600 million.
    assert min(x for x in fifth_roots(6) if x != 1) > 600_000_000
    assert min(x for x in fifth_roots(10) if x != 1) > 10**17
    # The seven external length valuations sum to at most 7*C for C
    # identity bases. Charge 7 to each such base; its component has only
    # the length contribution. For nonidentity bases the extra contribution
    # is at most the fifth valuation. The chosen supplier is nonidentity.
    # Thus the total supply beyond the chosen supplier's fifth valuation
    # is at most the larger of the two displayed budgets.
    one_other = max(7, 1) + max(7, 9) + 4 * max(7, 5)
    two_others = max(7, 1) + max(7, 17) + 4 * max(7, 5)
    debit = 2 + max(one_other, two_others)
    assert debit == 54  # demand >= n-2, giving v61(s^5-1) >= n-54.

    # The first bound applies for at most seven primes, the second for
    # exactly eight. For n>=191, the existing four-small-base rank proof
    # applies because v61(v)>=190. Both upper-bound 1040*v.
    seven = (1040 * 61 * 200) ** (2**12)
    eight = (1040 * 61 * 59_100_838_626_068_693 * 10**17) ** (2**10)
    bound = max(seven, eight)
    # With f=v_s(v)>=4, coprimality gives s^f*sigma(s^f) | 65*v,
    # so 16*s^8 <= 1040*v. All lifts preserve their field residue class;
    # the least positive nonidentity fifth root is nondecreasing with height.
    def first_impossible(power):
        def impossible(height, roots):
            modulus = 61**height
            least_root = min(x % modulus for x in roots if x % 61 != 1)
            return 16 * least_root**power > bound

        upper = 1
        while not impossible(upper, fifth_roots(upper)):
            upper *= 2
        roots = fifth_roots(upper)
        lower = 1
        while upper - lower > 1:
            mid = (lower + upper) // 2
            if impossible(mid, roots):
                upper = mid
            else:
                lower = mid
        assert not impossible(lower, roots) and impossible(upper, roots)
        return upper

    first = first_impossible(8)
    cap = first + debit - 1
    assert 190 < cap < MAX_LENGTH
    # 5 | f+1 and f=0 or 4 modulo 6, so the first possible exponent
    # after 4 is 24. For f>=24, the same component bound uses s^48.
    assert [f for f in range(4, 25) if (f + 1) % 5 == 0 and f % 6 in (0, 4)] == [4, 24]
    four_from = first_impossible(48) + debit
    return HeightCertificate(max_b, least, first, cap, four_from)


def check_supplier_height_ceiling(lengths, outputs, *, scan_bound=FLOOR):
    """Filter previously bounded prime lengths using a complete prime-output scan.

    outputs must record every (n,q) with q prime, q <= scan_bound and
    q | (61^n-1)/60 for each supplied n. Named factors above the floor
    do not affect the argument. With a smaller scan, carry all lengths on.
    """
    lengths = list(lengths)
    if scan_bound < FLOOR:
        return lengths
    if any(n < 191 or n > MAX_LENGTH or n % 6 != 5 or not prime(n) for n in lengths):
        raise ValueError('Expected the bounded prime lengths at 61 in the eleven-prime branch.')
    small_factor = {n for n, q in outputs if q <= FLOOR}
    cap = supplier_height_ceiling().max_length
    return [n for n in lengths if n in small_factor or n <= cap]


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to enable the certificate checks.')
    certificate = supplier_height_ceiling()
    print(f'Tested multiplicities through {certificate.max_multiplicity}; '
          f'least low root {certificate.least_low_root}.')
    print(f'First impossible supplier height {certificate.first_impossible_height}; '
          f'length at most {certificate.max_length} when all outputs exceed {FLOOR}.')
    print(f'Every chosen supplier has exponent exactly 4 for lengths from '
          f'{certificate.exponent_four_from_length} under the same hypotheses.')
