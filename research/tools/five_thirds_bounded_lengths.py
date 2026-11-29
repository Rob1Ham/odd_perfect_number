"""Sieve exponent lengths at 61 in the two-residue, eleven-prime 5/3 family.

A prime q congruent to 1 modulo 3 and coprime to 60*61*65 forbids every
multiple of ord_q(61). The published project exclusions supplement this test.
A surviving length only passes the stated tests.

The default run uses the Python standard library. Pass --brent-archive PATH
to check every base-61 row of Brent's 2011 factors.gz (plain or gzipped).
That pass uses python-flint's proved fmpz.is_prime() for archived factors,
then searches for prime outputs through one billion. Use --check-three-outputs
and --check-four-small to include the two independent interval constraints.
--check-residuals also includes the additional published Ochem–Rao factors
and tests lengths with one or more named outputs against the remaining slots.
Use --brent-archive PATH --check-all for the complete published and residual
replay including the supplier height, complete progression scan and component-at-23
checks. The final progression scan requires a C++17 compiler.
Additional deductions use the base-61 minus rows at 7, 37, 43 and 67 in the
2000 Millennium tables.
Sources: https://maths-people.anu.edu.au/~brent/factors.html and
https://maths-people.anu.edu.au/~brent/pub/pub200.html .
"""

import argparse
import gzip
from collections import defaultdict
from itertools import product
from math import gcd, isqrt, prod
from pathlib import Path

from five_thirds_four_small_primes import check_four_small_primes, exponent_ceiling
from five_thirds_length191 import check_four_remaining
from five_thirds_prime_outputs import prime_outputs
from five_thirds_residual_intervals import check_one_known_control, check_residual_intervals, stripped_output
from five_thirds_three_large import component_intervals, index, limit

PRIME_LIMIT = 2_000_000
LENGTH_LIMIT = 21533
EXCLUDED_CONSTANTS = 60 * 61 * 65
PRIOR = {11, 13, 17, 19, 23, 25, 29, 31, 35, 41, 47, 53, 59, 71, 83, 89,
         101, 107, 113, 131, 137, 149, 167, 173, 179}


def least_prime_factors(limit):
    factors = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if factors[p] != p:
            continue
        for n in range(p*p, limit+1, p):
            if factors[n] == n:
                factors[n] = p
    return factors


def order_mod_prime(p, factors, multiple=None):
    """Reduce a certified period, checking every prime divisor left in the order."""
    order = p-1 if multiple is None else multiple
    assert pow(61, order, p) == 1
    residual = order
    while residual > 1:
        factor = factors[residual]
        while residual % factor == 0:
            residual //= factor
        while order % factor == 0 and pow(61, order//factor, p) == 1:
            order //= factor
        if order % factor == 0:
            assert pow(61, order//factor, p) != 1
    assert pow(61, order, p) == 1
    return order


def surviving_lengths():
    # FiveThirdsBoundedExponent bounds 16*61^(2e) by A^1024. The raw
    # endpoint is 21537. The exponent is 4 modulo 6, hence at most 21532.
    a = 1040*61*200*(10**17)**4
    assert 16*61**(2*21537) < a**1024 < 16*61**(2*21538)
    assert LENGTH_LIMIT-1 == 21537-(21537-4) % 6
    factors = least_prime_factors(PRIME_LIMIT)
    witnesses = {}
    for q in range(7, PRIME_LIMIT+1, 3):
        if factors[q] != q or gcd(q, EXCLUDED_CONSTANTS) != 1:
            continue
        order = order_mod_prime(q, factors)
        if order <= LENGTH_LIMIT and gcd(order, 6) == 1:
            witnesses.setdefault(order, q)
    forbidden = PRIOR | witnesses.keys()
    # FiveThirdsLengthsThrough185 gives the lower exponent endpoint 190.
    allowed = [length for length in range(191, LENGTH_LIMIT+1, 6)
               if all(length % m for m in forbidden)]
    return witnesses, allowed


def brent_orders(path, is_prime):
    rows = []
    opener = gzip.open if path.suffix == '.gz' else open
    with opener(path, 'rt', encoding='ascii') as archive:
        for line in archive:
            fields = line.split()
            if not fields or fields[0] != '61':
                continue
            _, token, value = fields
            sign = token[-1]
            exponent = int(token[:-1])
            q = int(value)
            if sign not in ('+', '-') or exponent < 1 or q < 2:
                raise ValueError(f'Invalid base-61 row: {line.strip()}')
            expected = q-1 if sign == '+' else 1
            if pow(61, exponent, q) != expected:
                raise ValueError(f'Incorrect signed factor: {line.strip()}')
            rows.append((exponent, sign, q))
    if not rows:
        raise ValueError('No base-61 factor rows in this archive.')
    factors = least_prime_factors(2*max(n for n, _, _ in rows))
    witnesses = {}
    proved = 0
    admissible = 0
    for exponent, sign, q in rows:
        if q % 3 != 1 or gcd(q, EXCLUDED_CONSTANTS) != 1 or not is_prime(q):
            continue
        proved += 1
        period = 2*exponent if sign == '+' else exponent
        order = order_mod_prime(q, factors, period)
        if sign == '+':
            assert order % 2 == 0
        if order <= LENGTH_LIMIT and gcd(order, 6) == 1:
            admissible += 1
            witnesses[order] = min(q, witnesses.get(order, q))
    plus = sum(sign == '+' for _, sign, _ in rows)
    print(f'Base-61 archive rows: {len(rows)-plus} minus and {plus} plus. '
          f'{proved} eligible proved-prime rows, {admissible} with usable order, '
          f'{len(witnesses)} distinct usable orders.')
    return witnesses


def millennium_seven_and_forty_three(is_prime):
    # Row 7 prints p11 for the remaining prime after dividing by 60.
    seven = 52379047267
    assert (61**7-1)//60 == seven and is_prime(seven)
    assert seven % 3 == 1 and gcd(seven, EXCLUDED_CONSTANTS) == 1
    assert order_mod_prime(seven, least_prime_factors(7), 7) == 7

    # At length 43 the printed factor and the p45 occupy two large slots.
    # Neither is the actual fifth-root supplier lifting modulo 61^18
    # (FiveThirdsSmallNonsupplier). A third prime above 10^17 contradicts
    # FiveThirdsFourSlotSupport under the eleven-prime witness hypotheses.
    first = 5956707000538571084106691363703
    second = 164446796105869041894952007169259881366870041
    assert (61**43-1)//60 == first*second and first != second
    for q in (first, second):
        assert is_prime(q) and gcd(q, EXCLUDED_CONSTANTS) == 1 and q > 10**17
        assert order_mod_prime(q, least_prime_factors(43), 43) == 43
        assert pow(q, 5, 61) == 1 and pow(q, 5, 61**2) != 1


def exclude(lengths, orders, label, show=False):
    keep = []
    removed = []
    for length in lengths:
        if all(length % m for m in orders):
            keep.append(length)
        else:
            removed.append(length)
    print(f'{label}: excluded {len(removed)} distinct lengths; {len(keep)} remain.')
    if show:
        print('Newly excluded lengths:', *removed)
    print('First surviving lengths:', *keep[:10])
    return keep


def three_forced_outputs(length, factors):
    """Test three forced primes plus 61 and the distinct large supplier."""
    if len(factors) != 3 or len(set(factors)) != 3:
        raise ValueError('Three distinct forced primes are required.')
    for q in factors:
        assert 61 < q < 10**32 and q % 3 == 2 and pow(61, length, q) == 1
    states = [0]*4
    # Every cofactor exponent is at least four; the lower bound omits the
    # actual supplier, while the upper bound uses its geometric limit.
    for fixed in product(*(component_intervals(q) for q in factors)):
        lower = index(61, 190)*prod(lo for lo, _ in fixed)
        upper = limit(61)*limit(10**32)*prod(hi for _, hi in fixed)
        row = check_four_remaining(lower, upper, set(factors), max_free=3)
        states = [a+b for a, b in zip(states, row)]
    return sum(states)


def include_published_outputs(table, is_prime):
    source = Path(__file__).with_name('five_thirds_ochem_factors.txt')
    for line in source.read_text().splitlines():
        if line.startswith('#') or not line.strip():
            continue
        base, n, q = map(int, line.split())
        assert base == 61 and is_prime(n) and is_prime(q) and q > 65
        assert pow(61, n, q) == 1 and 61 % q != 1
        table[n].add(q)


def check_published_and_residuals(lengths, outputs, floor, is_prime):
    """Combine positive published factors with the complete small-factor scan."""
    table = defaultdict(set)
    for n, q in outputs:
        table[n].add(q)
    cube_exceptions = []
    square_exceptions = []
    for n in lengths:
        residual = stripped_output(n, table[n])
        residue = pow(residual, 5, 61**3)
        if residue == 1:
            cube_exceptions.append(n)
        if residue % 61**2 == 1:
            square_exceptions.append(n)
    print(f'Residual fifth powers equal to one modulo 61²: {square_exceptions}; '
          f'modulo 61³: {cube_exceptions}')
    include_published_outputs(table, is_prime)

    forbidden = [n for n in lengths if any(q % 3 == 1 for q in table[n])]
    keep = [n for n in lengths if n not in forbidden]
    print(f'Additional published forbidden outputs exclude {len(forbidden)} lengths: {forbidden}')
    print(f'{len(keep)} lengths remain after the published factor tests.')
    excluded = []
    for n in keep:
        # Named primes below the supplier are distinct from it by size.
        # The final scan found every prime up to floor. Stripping additional
        # named primes above floor preserves the bound on residual factors.
        known = sorted(table[n])
        if any(q > 10**32 and pow(q, 5, 61**3) == 1 for q in known):
            print(f'Open possible supplier coincidence at {n}.')
            continue
        if len(known) >= 3 and known[2] < 10**32:
            try:
                three_forced_outputs(n, known[:3])
                excluded.append(n)
            except ValueError as exc:
                print(f'Open three-output intervals at {n}: {exc}')
        elif known and len(known) <= 5:
            result = check_residual_intervals(n, known, floor, is_prime=is_prime)
            if result.excluded:
                excluded.append(n)
            elif len(known) >= 2:
                print(f'Open residual interval at {n}: {result.obstruction}')
    check_one_known_control(is_prime)
    survivors = [n for n in keep if n not in excluded]
    print(f'Residual and three-output exclusions ({len(excluded)}): {excluded}')
    print(f'{len(survivors)} numerical candidates remain, first {survivors[:6]}, '
          f'last {survivors[-1] if survivors else None}.')
    return survivors


def check_additional_outputs(lengths, outputs, floor, is_prime):
    """Every negative conclusion uses a verified divisor and the complete input scan."""
    from five_thirds_one_output_family import check_one_output_family

    table = defaultdict(set)
    for n, q in outputs:
        table[n].add(q)
    include_published_outputs(table, is_prime)
    source = Path(__file__).with_name('five_thirds_additional_outputs.txt')
    for line in source.read_text().splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        n, q = map(int, line.split())
        assert is_prime(n) and n > 61 and is_prime(q) and q > 65
        assert pow(61, n, q) == 1
        table[n].add(q)

    results = defaultdict(list)
    keep = []
    for n in lengths:
        known = sorted(table[n])
        if any(q % 3 == 1 for q in known):
            results['prime one modulo three'].append(n)
            continue
        distinct_from_supplier = all(q <= 10**32 or pow(q, 5, 61**3) != 1 for q in known)
        if 2 <= len(known) <= 5 and distinct_from_supplier:
            if check_residual_intervals(n, known, floor, is_prime=is_prime).excluded:
                results['multiple named outputs'].append(n)
                continue
        # A second named factor above the scan cutoff may be treated as
        # anonymous. Every prime below the cutoff must be accounted for.
        small = [q for q in known if q <= floor]
        if len(small) > 1:
            keep.append(n)
            continue
        for q in small or known:
            check = check_one_output_family(n, q, floor, is_prime=is_prime)
            if check.excluded:
                results[check.reason].append(n)
                break
        else:
            keep.append(n)
    for reason, hits in sorted(results.items()):
        print(f'{reason}: {len(hits)} excluded. Lengths: {hits}')
    return keep


def check_unfactored_lengths(lengths, outputs, scan_bound, is_prime):
    from five_thirds_length233_large_output import FLOOR
    from five_thirds_progression_scan import scan_lengths
    from five_thirds_supplier_height_ceiling import check_supplier_height_ceiling
    from five_thirds_unfactored_transfer import check_unfactored_transfers

    kept = check_supplier_height_ceiling(lengths, outputs, scan_bound=scan_bound)
    print(f'Supplier height leaves {len(kept)} candidate lengths: {kept}', flush=True)
    # Compute the deeper floor independently for each length. A discovered
    # positive factor returns to the named-prime argument.
    deeper = scan_lengths(kept, FLOOR)
    named = [n for n, qs in deeper.items() if qs]
    survivors = []
    if named:
        factors = [(n, q) for n, qs in deeper.items() for q in qs]
        survivors = check_additional_outputs(named, factors, FLOOR, is_prime)
    unnamed = [n for n, qs in deeper.items() if not qs]
    transfers = check_unfactored_transfers(unnamed, FLOOR, is_prime=is_prime)
    assert set(transfers) == set(unnamed)
    for n, result in transfers.items():
        if not result.excluded:
            print(f'Unresolved transfer at {n}: {result.reason}')
            survivors.append(n)
    print(f'Tested {len(unnamed)} lengths without a divisor through {FLOOR} '
          f'and {len(named)} with a named divisor.')
    return sorted(survivors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--brent-archive', type=Path, metavar='PATH',
                        help="Brent's factors.gz; requires python-flint")
    parser.add_argument('--prime-bound', type=int, default=10**9, metavar='N',
                        help='scan prime outputs up to N after the archive pass (default: one billion)')
    parser.add_argument('--write-prime-outputs', type=Path, metavar='PATH',
                        help='save each length and prime found in the final scan')
    parser.add_argument('--check-three-outputs', action='store_true',
                        help='also replay exact support intervals for lengths having three forced outputs')
    parser.add_argument('--check-four-small', action='store_true',
                        help='also check the four smallest free primes and the resulting height ceiling')
    parser.add_argument('--check-residuals', action='store_true',
                        help='also replay the additional published and residual factor tests')
    parser.add_argument('--check-length-233', action='store_true',
                        help='also run the length-233 cofactor support and exponent proof')
    parser.add_argument('--check-length-359', action='store_true',
                        help='also replay the residual factor and support proof at length 359')
    parser.add_argument('--check-all', action='store_true',
                        help='run every stage, including the length-383 transfer')
    args = parser.parse_args()
    if args.check_all:
        args.check_three_outputs = args.check_four_small = args.check_residuals = True
        args.check_length_233 = args.check_length_359 = True
    if args.check_length_359 and not args.check_length_233:
        parser.error('--check-length-359 follows --check-length-233.')
    if args.check_length_233 and not args.check_residuals:
        parser.error('--check-length-233 follows --check-residuals.')
    if args.check_residuals and not (args.check_three_outputs and args.check_four_small):
        parser.error('--check-residuals follows --check-three-outputs and --check-four-small.')
    if args.prime_bound < 2:
        parser.error('The prime-output bound must be at least two.')
    if (args.write_prime_outputs or args.check_three_outputs or args.check_four_small) and not args.brent_archive:
        parser.error('The final prime-output scan follows --brent-archive.')
    if not __debug__:
        parser.error('Run ordinary Python to retain the integer checks.')
    witnesses, surviving = surviving_lengths()
    print(f'{len(witnesses)} distinct forbidden orders with a prime witness at most {PRIME_LIMIT}.')
    print(f'{len(surviving)} baseline survivors through length {LENGTH_LIMIT}.')
    print('First 30 baseline lengths:', *surviving[:30])
    # The 191 deduction has a separate exact replay in five_thirds_length191.py.
    exclude(surviving, (191,), 'Baseline plus the length-191 exclusion')
    if args.brent_archive is None:
        return
    try:
        from flint import fmpz
    except ImportError:
        parser.error('The archive pass needs python-flint on the Python import path.')
    def is_prime(q):
        return bool(fmpz(q).is_prime())

    archive = brent_orders(args.brent_archive, is_prime)
    hits = {m: q for m, q in sorted(archive.items()) if any(n % m == 0 for n in surviving)}
    print('Archive orders affecting the baseline, with a proved prime witness:', hits)
    remaining = exclude(surviving, hits, '2011 archive alone against baseline', show=True)
    remaining = exclude(remaining, (191,), 'Additional length-191 exclusion', show=True)
    millennium_seven_and_forty_three(is_prime)
    remaining = exclude(remaining, (7,), 'Additional 2000 table row 7', show=True)
    remaining = exclude(remaining, (43,), 'Additional row 43 and two-large-prime ceiling', show=True)
    remaining = exclude(remaining, (5,), 'Additional four-free-prime length-5 exclusion')

    # Row 37 has a prime output one modulo three. At 67 two published
    # large primes fail the lift already modulo 61. A third must supply it.
    output = (61**37-1)//60
    assert is_prime(output) and output % 3 == 1
    remaining = exclude(remaining, (37,), 'Additional 2000 table row 37')
    pair = (5672941282190938732295369523461, 7525224795311420974568704601033981)
    assert pair[0] != pair[1]
    for q in pair:
        assert is_prime(q) and q > 10**17 and ((61**67-1)//60) % q == 0
        assert pow(q, 5, 61) != 1
    remaining = exclude(remaining, (67,), 'Additional row 67 and two-large-prime ceiling')
    assert all(is_prime(length) for length in remaining)
    print(f'{len(remaining)} prime lengths remain before the final scan.')
    outputs = list(prime_outputs(remaining, args.prime_bound))
    forbidden = {length for length, q in outputs if q % 3 == 1}
    keep = [length for length in remaining if length not in forbidden]
    print(f'{len(outputs)} prime outputs through {args.prime_bound}; '
          f'{len(forbidden)} additional lengths force a prime one modulo three.')
    print(f'{len(keep)} prime lengths remain, from {min(keep)} to {max(keep)}.')
    # The first length of the one-billion run is a useful construction
    # control: its geometric sum is composite, with a Fermat witness at 2.
    first_output = (61**233-1)//60
    assert gcd(2, first_output) == 1 and pow(2, first_output-1, first_output) != 1
    if args.write_prime_outputs:
        args.write_prime_outputs.write_text(''.join(f'{n} {q}\n' for n, q in outputs))

    if args.check_three_outputs:
        by_length = defaultdict(list)
        for n, q in outputs:
            by_length[n].append(q)
        excluded = {}
        for n in keep:
            qs = sorted(by_length[n])
            if len(qs) >= 3:
                try:
                    excluded[n] = three_forced_outputs(n, qs[:3])
                except ValueError as exc:
                    print(f'Unresolved support intervals for length {n}: {exc}')
        print(f'Three-output exclusions and interval-state counts: {excluded}')
        keep = [length for length in keep if length not in excluded]
        print(f'{len(keep)} candidates remain after these interval checks.')
    if args.check_four_small:
        bound, prefixes, splits = check_four_small_primes()
        ceiling = exponent_ceiling()
        keep = [length for length in keep if length-1 <= ceiling]
        print(f'Four smallest free primes have product at most {bound}; '
              f'prefix counts {prefixes}, {splits} subdivided.')
        print(f'Exponent at most {ceiling}; {len(keep)} candidate lengths remain.')
        if keep:
            print('First remaining lengths:', *keep[:10], 'Largest:', keep[-1])

    if args.check_residuals:
        keep = check_published_and_residuals(keep, outputs, args.prime_bound, is_prime)
    if args.check_length_233:
        from five_thirds_length233_exclusion import check_length_233_exclusion
        check_length_233_exclusion(recertify_floor=True)
        keep = [n for n in keep if n != 233]
        print(f'{len(keep)} numerical candidates remain. First lengths: {keep[:6]}; '
              f'last: {keep[-1] if keep else None}.')

    if args.check_length_359:
        from five_thirds_length359 import check_length_359_exclusion
        check_length_359_exclusion()
        keep = [n for n in keep if n != 359]
        print(f'{len(keep)} numerical candidates remain after 359. First lengths: {keep[:6]}; '
              f'last: {keep[-1] if keep else None}.')

    if args.check_all:
        from five_thirds_length383 import check_length_383_exclusion
        check_length_383_exclusion(recertify_floor=True)
        keep = [n for n in keep if n != 383]
        keep = check_additional_outputs(keep, outputs, args.prime_bound, is_prime)
        if args.prime_bound >= 10**9:
            from five_thirds_two_factor_lengths import check_two_factor_lengths
            print('Two-factor constraints and supplier heights:', check_two_factor_lengths(outputs))
        from five_thirds_two_factor_lengths import check_length_569_exclusion
        floor, supports, exponents = check_length_569_exclusion()
        keep = [n for n in keep if n != 569]
        print(f'Length 569: verified floor {floor}, {supports} supports, {exponents} exponents at 23.')
        keep = check_unfactored_lengths(keep, outputs, args.prime_bound, is_prime)
        if keep:
            print(f'{len(keep)} numerical candidates remain after all stages. '
                  f'First lengths: {keep[:6]}; last: {keep[-1]}.')
        else:
            print('0 numerical candidates remain in the eleven-prime, two-residue case.')


if __name__ == '__main__':
    main()
