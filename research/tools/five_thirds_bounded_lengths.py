"""Sieve exponent lengths at 61 in the two-residue, eleven-prime 5/3 family.

A prime q congruent to 1 modulo 3 and coprime to 60*61*65 forbids every
multiple of ord_q(61). The published project exclusions supplement this test.
A surviving length only passes the stated tests.

The default run uses the Python standard library. Pass --brent-archive PATH
to check every base-61 row of Brent's 2011 factors.gz (plain or gzipped).
That pass uses python-flint's proved fmpz.is_prime(). Two separate deductions
then check the base-61 minus rows at 7 and 43 in the 2000 Millennium tables.
Sources: https://maths-people.anu.edu.au/~brent/factors.html and
https://maths-people.anu.edu.au/~brent/pub/pub200.html .
"""

import argparse
import gzip
from math import gcd, isqrt
from pathlib import Path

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


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--brent-archive', type=Path, metavar='PATH',
                        help="Brent's factors.gz; requires python-flint")
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run ordinary Python to retain the integer checks.')
    witnesses, surviving = surviving_lengths()
    print(f'{len(witnesses)} distinct forbidden orders with a prime witness at most {PRIME_LIMIT}.')
    print(f'{len(surviving)} baseline survivors through length {LENGTH_LIMIT}.')
    print('First 30 baseline lengths:', *surviving[:30])
    # The 191 deduction has a separate exact replay in five_thirds_length191.py.
    exclude(surviving, (191,), 'Baseline plus the Python-only length-191 exclusion')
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
    remaining = exclude(remaining, (191,), 'Additional Python-only length-191 exclusion', show=True)
    millennium_seven_and_forty_three(is_prime)
    remaining = exclude(remaining, (7,), 'Additional 2000 table row 7', show=True)
    exclude(remaining, (43,), 'Additional 2000 table row 43 and two-large-prime ceiling', show=True)


if __name__ == '__main__':
    main()
