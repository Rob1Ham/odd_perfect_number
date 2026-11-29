"""Test exactly three primes above 10^8 in the twelve-prime family containing 23.

The cofactor v satisfies 61*sigma(v)=65*v, with at most nine distinct prime
factors. Its ordinary bases other than 23 are at least 401 and 5 modulo 6.
The accepted floors 23^30 and 61^106 and the prime-length floor 31 at 23
are proved in OddPerfect/FiveThirdsTwentyThreeExponent.lean.

Run with python-flint and a C++17 compiler. --min-x and --max-x restrict the
first additional ordinary prime to an inclusive range. Each range stands on
its own. At first base 401 the default uses a component-product gcd and 380
forced primes; --direct-401 replays the larger ordered-pair test there.
"""

from argparse import ArgumentParser
from collections import Counter
from itertools import islice
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_23 import D, FIXED, H, I4, LOW, TARGET, project_pairs
from five_thirds_twelve_global_29 import compare
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_global_83 import next_primes
from five_thirds_twelve_remaining_companions import scan


def scan_sources(scanner, bases, height, characters):
    """Keep every permissible output, including 23 as a divisor of another base's sum."""
    result = {}
    bases = sorted(bases)
    for i in range(0, len(bases), 32):
        raw = scan(scanner, bases[i:i+32], D, height, characters, minimum=23,
                   excluded=(41, 47))
        for p, entries in raw.items():
            result[p] = [(ell, factors, word) for ell, factors, word in entries
                         if (p != 23 or ell >= 31) and
                         all(q in FIXED or (q >= 401 and q % 6 == 5) for q in factors)]
    return result


def source_choices(pairs, rows):
    """Follow each smooth component until four distinct nonsmooth sources are known."""
    comparisons = set()
    needed = set()
    smooth_count = Counter()
    smooth = {p: [(ell, factors) for ell, factors, vector in entries if not vector]
              for p, entries in rows.items()}

    def extend(y, fixed, queue, chosen):
        if len(chosen) == 4:
            assert chosen[:2] == (23, 61)
            comparisons.add(tuple(sorted(chosen[2:])))
            return
        assert queue, f'Support {sorted(fixed)} has fewer than four established sources.'
        p, *tail = queue
        if p not in rows:
            needed.add(p)
            return
        extend(y, fixed, tail, (*chosen, p))
        for ell, factors in smooth[p]:
            extra = set(factors) - fixed - FIXED
            if any(q <= y for q in extra):
                continue
            forced = fixed | extra
            if len(forced) > 6 or LOW * prod(I4(q) for q in forced - {23, 61}) > TARGET:
                continue
            choices = (q for q in next_primes(y) if q not in forced)
            first_unused = list(islice(choices, 6 - len(forced)))
            assert len(first_unused) == 6 - len(forced)
            if prod(map(H, (*forced, *first_unused))) * H(D)**3 < TARGET:
                continue
            smooth_count[p, ell] += 1
            extend(y, forced, [*tail, *sorted(extra)], chosen)

    for x, y in pairs:
        extend(y, {23, 61, x, y}, [23, 61, x, y], ())
    return comparisons, needed, smooth_count


def verify_comparisons(checker, directory, comparisons, rows):
    # Use the established four-even-roles test after projecting out the
    # character at 3. Four vectors independent in 127 coordinates already
    # require at least four large prime factors in the full exponent vectors.
    outside = {p for pair in comparisons for p in pair}
    assert all(61 < x < y for x, y in comparisons)
    records = [(61, 5, 0, 1, 0, 0)]  # unused fifth role required by the file format
    for p, role in [(23, 41), (61, 47), *((p, p) for p in sorted(outside))]:
        for ell, _, word in rows[p]:
            if word:
                projected = word % (1 << 127)
                assert projected
                records.append((role, ell, projected >> 64, projected % (1 << 64), 0, 0))
    counts = compare(checker, directory, sorted(comparisons), records)
    assert all(int(row[2]) == 0 for row in counts)
    return int(counts[0][3])


def tag_sources_401(first_pairs, rows):
    """Use coprime component products to replace the second base by a forced prime."""
    from five_thirds_twelve_fixed import balanced_product
    from five_thirds_twelve_global_23 import HIGH

    least = min(y for x, y in first_pairs if x == 401)
    fixed = FIXED | {401}
    admissible = {p: [(n, small, w) for n, small, w in rows[p]
                      if all(q in fixed or q >= least for q in small)] for p in (23, 61, 401)}
    products = {}
    for p, entries in admissible.items():
        values = []
        for ell, small, word in entries:
            value = (fmpz(p)**ell - 1) // (p - 1)
            for q in small:
                assert value % q == 0
                while value % q == 0:
                    value //= q
            assert word and value > 1 and not value.is_square()
            values.append(value)
        products[p] = balanced_product(values)

    # An even row at 401 requires two distinct large primes. When its
    # residual is coprime to both other component products, the two
    # independent words at 23 and 61 need two further large primes.
    assert products[401].gcd(products[23] * products[61]) == 1
    assert {w for _, _, w in admissible[23]}.isdisjoint(w for _, _, w in admissible[61])
    del products

    # For an odd row at 401, at least one stripped prime is new. Pick a
    # genuine fourth source from this finite list of actual divisors.
    forced = {}
    for ell, small, word in admissible[401]:
        if word < (1 << 127):
            continue
        extra = set(small) - fixed
        assert extra
        if len(extra) > 3 or LOW * I4(401) * prod(map(I4, extra)) > TARGET:
            continue
        candidates = (q for q in next_primes(least - 6) if q not in extra)
        smallest = list(islice(candidates, 3 - len(extra)))
        assert len(smallest) == 3 - len(extra)
        if HIGH * H(401) * prod(map(H, (*extra, *smallest))) * H(D)**3 < TARGET:
            continue
        forced[ell] = min(extra)
    assert len(forced) == len(set(forced.values())) == 380
    return least, forced


def verify_tagged_401(checker, directory, least, forced, rows):
    fixed = FIXED | {401}
    tagged = set(forced.values())
    restricted = {p: [(n, small, word) for n, small, word in rows[p]
                      if all(q in fixed or q >= least for q in small)]
                  for p in (23, 61, 401, *tagged)}
    # Each actual fourth source forced above has only nonsmooth component
    # choices after the permitted small-prime filter.
    assert all(entries and all(word for _, _, word in entries) for entries in restricted.values())
    probes = verify_comparisons(checker, directory, {(401, q) for q in tagged}, restricted)
    print(f'At 401, 380 forced fourth sources exclude all 2594 second bases '
          f'after {probes} XOR probes.', flush=True)


def verify(minimum=401, maximum=D, *, direct_401=False):
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    all_pairs = project_pairs(3)
    assert len(all_pairs) == 11451
    pairs = sorted((x, y) for x, y in all_pairs if minimum <= x <= maximum)
    assert pairs
    # Keep all small opening labels. In the worst case the known bases
    # are 23,61,x,y and two others at most D, leaving 12 label doublings.
    height = fmpz(1170 * 23 * 61 * max(x*y for x, y in all_pairs) * D**2)**4096
    special = [(x, y) for x, y in pairs if x == 401 and not direct_401]
    direct = [(x, y) for x, y in pairs if x != 401 or direct_401]
    assert not special or len(special) == 2594
    bases = {23, 61, *(p for pair in direct for p in pair)}
    if special:
        bases.add(401)
    chars = character_moduli(prime_flags(1000), count=128)
    assert chars[0][0] == 3
    print(f'Testing {len(pairs)} of {len(all_pairs)} ordered pairs, {len(bases)} initial sources.',
          flush=True)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner = compile_tool(work, 'five_thirds_component_factors')
        checker = compile_tool(work, 'five_thirds_five_character_pairs')
        rows = scan_sources(scanner, bases, height, chars)
        if special:
            least, forced = tag_sources_401(special, rows)
            rows.update(scan_sources(scanner, set(forced.values()) - set(rows), height, chars))
            verify_tagged_401(checker, work, least, forced, rows)
        if direct:
            while True:
                comparisons, needed, smooth = source_choices(direct, rows)
                if not needed:
                    break
                rows.update(scan_sources(scanner, needed, height, chars))
            probes = verify_comparisons(checker, work, comparisons, rows)
            print(f'{len(comparisons)} four-source groups passed {probes} XOR probes. '
                  f'Smooth branches: {dict(sorted(smooth.items()))}.', flush=True)
    print(f'Excluded all {len(pairs)} selected pairs at exactly three large primes.', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--min-x', type=int, default=401)
    parser.add_argument('--max-x', type=int, default=D)
    parser.add_argument('--direct-401', action='store_true',
                        help='use the larger ordered-pair scan also when the first base is 401')
    args = parser.parse_args()
    verify(args.min_x, args.max_x, direct_401=args.direct_401)
