"""Use the two-large-prime limit on Phi_L(23) to exclude actual factor patterns.

The progression scan is exhaustive through the selected cutoff, including
the 10^8 small-prime range. A returned exclusion requires an explicit
forbidden prime, three distinct large prime factors, or one large prime and
a remaining composite integer that cannot be a power of a single prime.
"""

from argparse import ArgumentParser
from pathlib import Path
from subprocess import check_output
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_progression_scan import scan_lengths
from five_thirds_twelve_23_prime_candidates import candidates
from five_thirds_twelve_global_23_four import D
from five_thirds_twelve_global_47_53 import compile_tool


def exclusion(ell, factors):
    large = [q for q in factors if q > D]
    if not large:
        return None
    if any(q % 3 == 1 for q in large):
        return 'forbidden prime'
    if len(large) >= 3:
        return 'three explicit large primes'

    remainder = (fmpz(23)**ell-1)//22
    for q in factors:
        assert remainder % q == 0
        while remainder % q == 0:
            remainder //= q
    if remainder == 1:
        return None
    if len(large) == 2:
        return 'two large primes plus coprime remainder'
    if remainder.is_perfect_power():
        return None
    # With at most one further prime, a non-power remainder must itself
    # be prime. In a witness this prime has residue 2 modulo 3.
    if remainder % 3 != 2:
        return 'forced prime has forbidden residue'
    if pow(fmpz(2), remainder-1, remainder) != 1:
        return 'composite non-power remainder'
    return None


def eliminated_lengths(lengths, cutoff):
    assert cutoff >= D
    rows = scan_lengths(lengths, cutoff, base=23)
    # Compare every small factor with the independent component sieve.
    # Only certified positive factors above D are used for an exclusion.
    with TemporaryDirectory() as tmp:
        scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
        raw = check_output([scanner, str(D), '23', str(max(rows)), '401'], text=True)
    small = {}
    for line in raw.splitlines():
        base, ell, *factors = map(int, line.split())
        assert base == 23
        small[ell] = tuple(factors)
    excluded = {}
    for ell, factors in rows.items():
        assert small[ell] == tuple(q for q in factors if q <= D)
        reason = exclusion(ell, factors)
        if reason:
            excluded[ell] = reason
    return excluded


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=10**10)
    parser.add_argument('--list', action='store_true')
    parser.add_argument('--combined', action='store_true', help='also apply the published-factor and support-conditioned exclusions')
    args = parser.parse_args()
    if args.bound < D:
        parser.error(f'--bound must be at least {D} for the complete small-prime range')
    lengths = candidates()
    excluded = eliminated_lengths(lengths, args.bound)
    if args.bound == 10**10:
        assert len(excluded) == 177
    print(f'{len(excluded)} lengths excluded with the progression scan through {args.bound}.')
    if args.list:
        for ell, reason in excluded.items():
            print(ell, reason)
    if args.combined:
        from five_thirds_twelve_23_conditioned import selected_lengths
        from five_thirds_twelve_23_crombie import verify as crombie
        from five_thirds_twelve_23_published_remainders import covered_lengths
        published = covered_lengths()
        with TemporaryDirectory() as tmp:
            scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
            archive = crombie(scanner)
            # The independent conditioned replay proves all selected rows
            # impossible. Its public verifier can be run once, separately.
            conditioned = set(selected_lengths(scanner)) & set(lengths)
        assert len(conditioned) == 128 and len(published) == 18
        surviving = sorted(set(lengths) - set(excluded) - published - archive - conditioned)
        from five_thirds_twelve_23_valuation_supply import nontrivial_roots
        if args.bound == 10**10:
            assert (len(surviving), min(surviving), max(surviving)) == (451, 631, 11657)
        print(f'{len(surviving)} of {len(lengths)} lengths remain after all four tests.')
        if surviving:
            assert min(surviving) >= 631 and min(nontrivial_roots(297)) > 10**403
            print('The least possible length is at least 631, forcing a supplier above 10^403.')
        if args.list:
            print(' '.join(map(str, surviving)))
