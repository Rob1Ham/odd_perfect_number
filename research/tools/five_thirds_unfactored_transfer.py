"""Transfer the length-233 support calculation to unfactored geometric sums.

The two-residue 5/3 branch has at most eight primes in the 65/61 cofactor.
It has at most six potential suppliers at 61 and at most two bases above
10^17. Each ordinary base is 5 modulo 6, with positive exponent 0 or 4
modulo 6. For each prime length n, assume every output prime of
G=(61^n-1)/60 is above 500363689985. Two outputs distinct from a high
fifth-root supplier leave up to four ordinary bases. This replay covers all
their possible cardinalities.

Run with python-flint. `python five_thirds_unfactored_transfer.py 587 641`
certifies the floor with the compiled progression sieve. Use `--gcd-floor`
for an independent polynomial product certificate or `--assume-floor` to
test proposed rows before the prime scan.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from math import ceil, floor, isqrt, prod

from flint import fmpz

from five_thirds_length233_exclusion import eligible_prime_orders
from five_thirds_length233_large_output import FLOOR, progression_product_gcd
from five_thirds_length233_supports import SCALE, generate_support_intervals
from five_thirds_one_output_family import exclude_supplier_pair, fifth_roots, odd_length_multiple
from five_thirds_three_large import index, limit


@dataclass(frozen=True)
class TransferCheck:
    excluded: bool
    reason: str


@cache
def finite_component_product():
    """One exact balanced product covers every finite exponent bin for any row."""
    blocks = []
    block = fmpz(1)
    count = 0
    s = 5
    while (s - 1) * s**4 <= 10**32:
        e = 4
        while (s - 1) * s**e <= 10**32:
            component = (s**(e + 1) - 1) // (s - 1)
            assert component < 10**47
            block *= component
            count += 1
            if count % 256 == 0:
                blocks.append(block)
                block = fmpz(1)
            e += 2 if e % 6 == 4 else 4
        s += 6
    blocks.append(block)
    while len(blocks) > 1:
        pairs = [a * b for a, b in zip(blocks[::2], blocks[1::2])]
        if len(blocks) % 2:
            pairs.append(blocks[-1])
        blocks = pairs
    product = blocks[0]
    assert count == 425076 and product.gcd((61**233 - 1) // 60) == 1
    return product


@cache
def common_terminal_check():
    """Enumerate the supports, validate primes and test every admissible length at 23."""
    rows = generate_support_intervals()
    assert len(rows) == 4080
    allowed = {5, 13, 61}
    for row in rows:
        assert (23, 24) in row.components
        allowed.update(p for p, _ in row.components)
    allowed.remove(23)
    assert len(allowed) == 4136 and all(fmpz(q).is_prime() for q in allowed)
    ceiling = 80000
    # B={23,61}, at most eight cofactor primes. The rank height theorem gives
    # 1040*v <= (1040*23*61)^(2^14); hence e<ceiling and e+1<=ceiling.
    assert (1040 * 23 * 61)**(2**14) < 23**ceiling
    orders = eligible_prime_orders(allowed, ceiling)
    assert len(orders) == 21 and all(q != 61 for q, _, _ in orders)
    mod = 61**8
    inverse = pow(22, -1, mod)
    residue = pow(23, 25, mod)
    count = 0
    for ell in range(25, ceiling + 1):
        if ell % 6 in (1, 5):
            rest = (residue - 1) * inverse % mod
            for q, order, initial in orders:
                if ell % order:
                    continue
                quotient = ell // order
                weight = initial
                while quotient % q == 0:
                    quotient //= q
                    weight += 1
                rest = rest * pow(q, -weight, mod) % mod
            # Once gcd(sigma(23^e),G)=1 is established for the specific row,
            # the remaining factor in a witness is a power of the high supplier.
            assert pow(rest, 5, mod) != 1
            count += 1
        residue = 23 * residue % mod
    assert count == 26659
    return ceiling


def first_common_length(output, ceiling):
    """Return an actual admissible length with shared output, or None."""
    # Every admissible ell divides E. The large exponent tests all 26659
    # possible gcds in one modular exponentiation; a positive common divisor
    # of 23^E-1 alone does not necessarily divide 23^ell-1 for any such ell.
    exponent = fmpz(odd_length_multiple(ceiling))
    common = (pow(fmpz(23), exponent, output) - 1).gcd(output)
    if common > 1:
        residue = pow(fmpz(23), 25, common)
        for ell in range(25, ceiling + 1):
            if ell % 6 in (1, 5) and (residue - 1).gcd(common) > 1:
                return ell
            residue = 23 * residue % common
    return None


def check_unfactored_transfers(lengths, certified_floor, *, is_prime=None):
    """Assume a complete inclusive prime-output scan to the supplied floor for every row."""
    if not __debug__:
        raise RuntimeError('Run ordinary Python to retain arithmetic checks.')
    if certified_floor < FLOOR:
        raise ValueError(f'The common intervals require a certified floor of at least {FLOOR}.')
    if is_prime is None:
        is_prime = lambda n: bool(fmpz(n).is_prime())
    result = {}
    baseline = SCALE * index(61, 232)
    # high_supplier_of_live_capacity with m=6 and b=26 supplies a
    # nonidentity fifth root of height 27 whenever 6*26 < n-2.
    supplier_floor = min(r for r in fifth_roots(27) if r != 1)
    assert supplier_floor > 10**47
    assert SCALE * limit(61) * limit(supplier_floor) <= ceil(baseline) + 1
    for n in dict.fromkeys(lengths):
        if n <= 61 or n % 6 != 5 or not is_prime(n):
            raise ValueError(f'Expected a prime length greater than 61, equal to 5 mod 6: {n}')
        if n - 2 <= 6 * 26:
            result[n] = TransferCheck(False, 'The six-live-source bound does not force height 27.')
            continue
        output = fmpz((61**n - 1) // 60)
        assert output.gcd(65 * 61) == 1
        if all(pow(fmpz(a), output - 1, output) == 1 for a in (2, 3, 5, 7, 11)):
            result[n] = TransferCheck(False, 'No Fermat compositeness witness among the five tested bases.')
            continue
        if output.is_perfect_power():
            result[n] = TransferCheck(False, 'The geometric sum is a perfect power.')
            continue
        # A composite nonpower has >=2 distinct primes. If only one of these
        # differed from our chosen supplier, the pair-exclusion test would fail.
        issue = exclude_supplier_pair(n, int(output), certified_floor)
        if issue:
            result[n] = TransferCheck(False, issue)
            continue
        new = SCALE * index(61, n - 1)
        assert (floor(new), ceil(new)) == (floor(baseline), ceil(baseline))
        # Replacing the old G cannot change the finite-component divisor filter
        # when every finite sigma is coprime to both outputs. Every such sigma
        # is smaller than the high supplier itself. The common upper interval
        # accommodates any exponent at 61 at least n-1 and the supplier index.
        if finite_component_product().gcd(output) != 1:
            result[n] = TransferCheck(False, 'A finite ordinary divisor sum shares a factor with G.')
            continue
        ell = first_common_length(output, common_terminal_check())
        if ell is not None:
            result[n] = TransferCheck(False, f'G and the 23 component share an output at length {ell}.')
            continue
        result[n] = TransferCheck(True, 'All 4080 supports fail the component at 23.')
    return result


def recertify_floor(length, cutoff):
    """Decide the exact inclusive floor using a covering polynomial block."""
    if length <= 61 or not fmpz(length).is_prime() or cutoff < 2:
        raise ValueError('Expected a prime length greater than 61 and a positive prime cutoff.')
    count = (cutoff - 1) // (2 * length)
    root = isqrt(max(count, 1) - 1) + 1
    block = 1 << (root - 1).bit_length()
    # Every prime output of this prime length has order length at 61 and
    # is in 1+2*length*k. Multiplying composites and extra terms is safe.
    common = fmpz(progression_product_gcd(length, block))
    if common == 1:
        return True
    # The square block can extend beyond the requested range. Factor only
    # this gcd, whose prime factors divide individual terms <=1+2*n*block².
    factors = common.factor()
    assert prod(p**e for p, e in factors) == common and all(p.is_prime() for p, _ in factors)
    return all(p > cutoff for p, _ in factors)


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('lengths', type=int, nargs='+')
    method = parser.add_mutually_exclusive_group()
    method.add_argument('--assume-floor', action='store_true',
                        help='test the transfer conditionally without recertifying the floor')
    method.add_argument('--gcd-floor', action='store_true',
                        help='use an independent polynomial product instead of the progression sieve')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Use ordinary Python to retain arithmetic checks.')
    lengths = list(dict.fromkeys(args.lengths))
    for n in lengths:
        if not fmpz(n).is_prime() or n <= 61 or n % 6 != 5:
            parser.error(f'Invalid prime length {n}.')
    if args.assume_floor:
        eligible = lengths
    elif args.gcd_floor:
        eligible = [n for n in lengths if recertify_floor(n, FLOOR)]
    else:
        from five_thirds_progression_scan import scan_lengths
        hits = scan_lengths(lengths, FLOOR)
        eligible = [n for n in lengths if not hits[n]]
    for n in set(lengths).difference(eligible):
        print(f'{n}: an output prime is at or below the required floor.', flush=True)
    for n, row in check_unfactored_transfers(eligible, FLOOR).items():
        status = 'conditionally excluded' if args.assume_floor and row.excluded else 'excluded' if row.excluded else 'open'
        print(f'{n}: {status}. {row.reason}', flush=True)


if __name__ == '__main__':
    main()
