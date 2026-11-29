"""Screen possible prime lengths at 23 on full twelve-prime support with four large primes.

For each prime length, retain every possible support interval containing all
the actual output primes up to 10^8. The largest compatible product of the
five small opening labels bounds the height for that length. Use --list to
emit the surviving prime lengths, whose remaining component sums are open.
"""
from argparse import ArgumentParser
from functools import cache
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_23_four import D, H, support_intervals
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_pairs import component_cap
from five_thirds_twelve_23_length_divisors import certify_factor, four_large_quotients
from five_thirds_twelve_characters import character_moduli
from five_thirds_twelve_23_valuation_supply import supply_bound


# Ochem and Rao, checkfacts.txt, base 23. Each forbidden output here lies
# above the initial sieve cutoff. The verifier proves primality and divisibility.
PUBLISHED_FACTORS = {
    401: 147025045097575315157171403912356952490614901324041019,
    431: 784388107,
    433: 9132556182055807,
    449: 862362871,
    457: 162625279,
    479: 453988590607,
    503: 7206365311,
    521: 62801587964164183724538661,
    547: 4389141135291511,
    571: 362785993,
    577: 2557069362921000389516474758264552246548299326117,
    607: 3460590691296511,
    619: 96739306776736859303338201,
    643: 4909368419690563,
    647: 4683454523599276044811,
    677: 182795364093486961450567126267,
    701: 4831857007,
    709: 404368134917172125263,
    727: 15802156333,
    743: 738714289813,
    757: 37879570653151,
    761: 5156940853,
    821: 94142407407679,
    827: 2851899577,
    829: 751447051,
    839: 2163688711,
    853: 157552513,
    863: 38362097738971,
    883: 27954049636208888947,
    991: 837523831,
    1013: 41912318273085529,
    1091: 110581579,
    1109: 34844580821383,
    1163: 6290668521593156083,
    1187: 157308611663592583,
    1193: 44860175468344510410692587,
    1279: 480728222421537403848036583,
    1291: 1820201557,
    1297: 5471145403282399,
    1303: 306455048290189399,
    1361: 6456505063,
    1367: 13390390017007,
    1373: 4016816162065513,
    1429: 22044911491,
    1433: 10283560519,
    1447: 119551141,
    1459: 602421090601123,
}


PUBLISHED_PAIRS = {
    419: (3904770000891349436529701, 17082016968529935477246333655949),
    463: (1041878539913567639291, 237986066504947961799657719706294719),
    557: (24868197058781789, 28571460877623803),
    587: (827722084907987, 192188071485970550942162514899),
    997: (561803519, 5744684845727),
}


def candidates():
    flags = prime_flags(D)
    primes = [p for p in range(401, D, 6) if flags[p]]
    intervals, _ = support_intervals(primes)

    @cache
    def largest_product(required, *, with_supplier=False):
        best = 0
        for x, y, first, end in (supplier_intervals if with_supplier else intervals):
            extra = [q for q in required if q != x and q != y]
            if not extra:
                z = primes[end-1]
            elif len(extra) == 1 and primes[first] <= extra[0] <= primes[end-1]:
                z = extra[0]
            else:
                continue
            best = max(best, x*y*z)
        return best

    @cache
    def height(maximum):
        return fmpz(1170*23*61*maximum)**8192

    maximum = largest_product(())
    global_height = height(maximum)
    cap = component_cap(global_height, 23)
    assert cap == 63976
    with TemporaryDirectory() as tmp:
        scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
        records = run([scanner, str(D), '23', str(cap), '401'], check=True,
                      capture_output=True, text=True).stdout.splitlines()
    # Indices below 389 are excluded by the separate low-index tests.
    # The scanner additionally permits four small labels as exceptions;
    # test all returned factors against the actual allowed ordinary primes.
    retained = {}
    required_for_length = {}
    count_after_sieve = 0
    count_after_support = 0
    for record in records:
        base, ell, *small = map(int, record.split())
        assert base == 23 and flags[ell]
        if ell < 389 or any(q < 401 or q % 6 != 5 for q in small):
            continue
        assert all(flags[q] and pow(23, ell, q) == 1 for q in small)
        count_after_sieve += 1
        maximum = largest_product(tuple(small))
        if maximum:
            count_after_support += 1
            if 18 * fmpz(23)**(2*(ell-1)) <= height(maximum):
                retained[ell] = maximum
                required_for_length[ell] = tuple(small)
    assert list(retained) == sorted(retained)
    total = sum(flags[389:cap+1])
    assert (total, count_after_sieve, count_after_support, len(retained)) == (6335, 4937, 4671, 4584)
    assert len(PUBLISHED_FACTORS) == 47 and PUBLISHED_FACTORS.keys() <= set(retained)
    for ell, q in PUBLISHED_FACTORS.items():
        assert q > D and q % 3 == 1
        certify_factor(ell, q)
    assert PUBLISHED_PAIRS.keys() <= set(retained) - PUBLISHED_FACTORS.keys()
    chars = character_moduli(prime_flags(1000), count=128)
    with TemporaryDirectory() as tmp:
        scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
        four_large_quotients(scanner, chars, global_height, PUBLISHED_PAIRS)
    result = [ell for ell in retained if ell not in PUBLISHED_FACTORS and ell not in PUBLISHED_PAIRS]
    assert (len(result), min(result), max(result)) == (4532, 499, 63949)
    loss, exponent_limit, supplier = supply_bound()
    upper = H(23) * H(61) * H(D)**3 * H(int(supplier))
    supplier_intervals, _ = support_intervals(primes, upper=upper)
    triples = sum(last-first for _, _, first, last in supplier_intervals)
    assert (len(supplier_intervals), triples) == (2125, 4557301)
    eligible = [ell for ell in result if ell <= exponent_limit + 1]
    final = []
    for ell in eligible:
        maximum = largest_product(required_for_length[ell], with_supplier=True)
        if maximum and 1170*fmpz(23)**(11*(ell-1)-loss) <= height(maximum):
            final.append(ell)
    assert (len(eligible), len(final), min(final), max(final)) == (818, 787, 499, 11657)
    print(f'The necessary large supplier leaves {triples} possible small-prime triples.')
    print(f'The 23-adic supply bound retains {len(eligible)} globally and '
          f'{len(final)} after applying it to the compatible small primes.')
    return final


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--list', action='store_true')
    args = parser.parse_args()
    values = candidates()
    print(f'Of 6335 prime lengths, 4937 pass the small-factor sieve, 4671 are compatible '
          f'with some support, and 4584 pass its height bound. Published forbidden '
          f'factors exclude another 47 and pairs of large outputs exclude five more. '
          f'4532 remain before the 23-adic supply check.')
    print(f'First five {values[:5]}; last five {values[-5:]}.')
    if args.list:
        print(' '.join(map(str, values)))
