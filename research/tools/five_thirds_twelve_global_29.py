"""Test 29 as the least ordinary prime in the two-residue twelve-prime branch.

Here 61*sigma(v)=65*v, at most nine primes divide v, and every prime except
61 is 5 modulo 6. All component exponents are 0 or 4 modulo 6; at 61 the
length has a prime divisor equal to 5 modulo 6. Count the primes above
10^8. The ordered index bounds and the remaining quadratic-character tests
use python-flint and a C++17 compiler.
"""

from collections import defaultdict
from itertools import islice
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_83 import LARGE, next_primes
from five_thirds_twelve_pairs import TARGET, index, limit
from five_thirds_twelve_remaining_companions import scan


FIXED = (29, 61)
SCALE = 1170 * prod(FIXED)
TUPLE_SCREEN = 300000


def full_tuples(large_count):
    """Enumerate the small bases remaining after at least four large ones."""
    results = []
    visited = 0
    largest = 0

    def visit(prefix, lower, upper, slots):
        nonlocal visited, largest
        visited += 1
        if lower > TARGET:
            return
        if upper >= TARGET:
            assert slots == 0, 'A shorter prefix already straddles the target.'
            results.append(prefix)
            return
        if not slots:
            return
        # I(q) > 1+1/q and H(q)^slots <= q/(q-slots).
        start = max((prefix[-1] if prefix else 29) + 6, int(lower / (TARGET - lower)) + 1)
        end = int(slots * TARGET / (TARGET - upper))
        largest = max(largest, end)
        for q in range(start + (5 - start) % 6, end + 1, 6):
            if fmpz(q).is_prime():
                visit((*prefix, q), lower * index(q), upper * limit(q), slots - 1)

    visit((), prod(map(index, FIXED)), prod(map(limit, FIXED)) * limit(LARGE)**large_count,
          7 - large_count)
    return results, visited, largest


def first_bases(large_count, wanted):
    """List every possible ordered prefix of a specified length."""
    # 83 and all smaller eligible ordinary bases after 29 make the index too high.
    lower = prod(map(index, FIXED))
    assert lower * index(83) > TARGET
    upper = prod(map(limit, FIXED)) * limit(LARGE)**large_count
    # At least 'wanted' further small primes are necessary even before the
    # remaining geometric constraints on their exponents are imposed.
    assert upper * prod(map(limit, islice(next_primes(83), wanted - 1))) < TARGET
    results = []

    def extend(prefix, after, lo, hi):
        available = 7 - large_count - len(prefix)
        for p in next_primes(after):
            least = [p, *islice(next_primes(p), available - 1)]
            assert len(least) == available
            if hi * prod(map(limit, least)) < TARGET:
                return
            if lo * index(p) <= TARGET:
                row = (*prefix, p)
                if len(row) == wanted:
                    results.append(row)
                else:
                    extend(row, p, lo * index(p), hi * limit(p))
        raise AssertionError('The geometric bound should cut off this range.')

    extend((), 83, lower, upper)
    return results


def verify_low(singles, rows):
    # A smooth prime-length component forces every displayed factor into
    # the cofactor except 5 and 13. The smooth length five at 347 forces
    # 311, smaller than the assumed second ordinary base 347.
    expected = {(61, 5): (5, 131, 21491), (131, 5): (5, 61, 973001),
                (173, 5): (9431, 95531), (347, 5): (311, 46753151),
                (347, 7): (39577763, 44236319)}
    sources = {29, 61, *singles, 21491, 973001, 9431, 39577763}
    smooth = {(p, ell): small for p in sources for ell, small, word in rows[p] if not word}
    assert smooth == expected
    assert 311 < 347
    for (p, ell), factors in smooth.items():
        assert (p**ell - 1) // (p - 1) == prod(factors)
        assert all(fmpz(q).is_prime() for q in factors)
    words = {p: [w for _, _, w in rows[p] if w] for p in sources}
    assert all(words.values())
    third = [w for p in (*singles, 973001, 9431, 39577763) for w in words[p]]
    for first in (61, 21491):
        assert set(words[first]).isdisjoint(words[29])
        independent_selections(words[first], words[29], third, [])
    print('At most one large prime would require two, and two would require three.', flush=True)

def four_source_choices(pairs, rows):
    """Find four actual nonsmooth sources for each three-large-prime case."""
    needed = set()
    comparisons = defaultdict(set)
    smooth = {p: [(ell, small) for ell, small, word in components if not word]
              for p, components in rows.items()}

    def extend(second, mandatory, queue, chosen):
        if len(chosen) == 4:
            comparisons[chosen[:2]].add(chosen[2:])
            return
        assert queue, f'Shortage of nonsmooth sources on {mandatory}.'
        p, *tail = queue
        if p not in rows:
            needed.add(p)
            return
        # Test all nonsmooth choices together. A smooth component forces
        # more actual prime labels, which can in turn provide new sources.
        extend(second, mandatory, tail, (*chosen, p))
        for _, small in smooth[p]:
            extra = set(small).difference(mandatory, {5, 13})
            if any(q <= second for q in extra):
                continue
            forced = mandatory | extra
            if len(forced) > 6 or prod(index(q) for q in forced) > TARGET:
                continue
            available = (q for q in next_primes(second) if q not in forced)
            smallest = list(islice(available, 6 - len(forced)))
            assert len(smallest) == 6 - len(forced)
            if prod(map(limit, (*forced, *smallest))) * limit(LARGE)**3 < TARGET:
                continue
            extend(second, forced, [*tail, *sorted(extra)], chosen)

    for x, y in pairs:
        # At most two further small primes may occur, both greater than y.
        extend(y, {29, 61, x, y}, [29, 61, x, y], ())
    return comparisons, needed


def compare(checker, work, pairs, records):
    """Pass the actual vectors to the existing five-role checker."""
    pairs_file, rows_file = work / 'small-pairs', work / 'component-rows'
    with pairs_file.open('w') as stream:
        print(len(pairs), file=stream)
        for pair in pairs:
            print(*pair, file=stream)
    with rows_file.open('w') as stream:
        print(len(records), file=stream)
        for row in sorted(records):
            print(*row, file=stream)
    result = run([checker, pairs_file, rows_file], capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(f'Character test failed: {result.stderr.strip()}')
    counts = [line.split() for line in result.stdout.splitlines()]
    assert [row[0] for row in counts] == ['even', '41', '47', 'x', 'y']
    return counts


def verify_middle(checker, directory, comparisons, rows):
    """Test independence of four sources after projection onto 127 characters."""
    total = 0
    for (a, b), right in comparisons.items():
        pairs = sorted({tuple(sorted(pair)) for pair in right})
        outside = {p for pair in pairs for p in pair}
        assert all(p > 61 for p in outside) and not outside.intersection({a, b})
        # Use just the checker's four-even-roles comparison. Projecting away
        # the bit for 3 puts every input in those roles, and independence
        # after projection implies independence of the full vectors. The
        # unused fifth role (61) needs one input record for file validation.
        records = [(61, 5, 0, 1, 0, 0)]
        for p, role in [(a, 41), (b, 47), *((p, p) for p in sorted(outside))]:
            for ell, _, word in rows[p]:
                if word:
                    projected = word % (1 << 127)
                    assert projected
                    records.append((role, ell, projected >> 64, projected % (1 << 64), 0, 0))
        counts = compare(checker, directory, pairs, records)
        assert all(int(row[2]) == 0 for row in counts)
        total += len(right)
        print(f'The fixed sources {a},{b} give {len(right)} independent '
              'four-source comparisons.', flush=True)
    assert total == 737

def verify_four(checker, directory, tuples, rows, *, least=29):
    """Test the four even ordinary sources and all their possible odd choices."""
    by_least = defaultdict(list)
    for x, y, z in tuples:
        by_least[x].append((y, z))
    for x, pairs in by_least.items():
        pairs = sorted(pairs)
        # The five-character checker calls its two fixed ordinary roles 41
        # and 47. Here the corresponding actual bases are least and x. The
        # checker receives their actual computed words with only these
        # two role identifiers renamed. The two outside tags stay y,z.
        labels = {least: 41, x: 47}
        common = {5, 13, least, 61, x}
        possible = defaultdict(list)
        for y, z in pairs:
            for p in (least, 61, x, y, z):
                possible[p].append({y, z})
        assert len({labels.get(p, p) for p in possible}) == len(possible)
        records = []
        for p, eligible in possible.items():
            for ell, small, word in rows[p]:
                others = sorted(set(small).difference(common))
                if not any(pair.issuperset(others) for pair in eligible):
                    continue
                assert word and len(others) <= 2
                tags = others + [0] * (2 - len(others))
                records.append((labels.get(p, p), ell, word >> 64, word % (1 << 64), *tags))
        counts = compare(checker, directory, pairs, records)
        pins = sum(int(row[2]) for row in counts)
        print(f'At {x}, checked {len(pairs)} tuples, {len(records)} component rows, '
              f'and {pins} fixed odd choices.', flush=True)

def large_prime_rows(scanner, bases, height, characters):
    rows = {}
    bases = sorted(bases)
    for i in range(0, len(bases), 40):
        raw = scan(scanner, bases[i:i+40], LARGE, height, characters, minimum=29)
        # Index at 29,61,83 already exceeds the target, so 41 and 47
        # (specially permitted by the C++ scanner) and all other new
        # ordinary prime outputs through 83 cannot occur.
        for p, components in raw.items():
            rows[p] = [(n, small, word) for n, small, word in components
                       if all(q in {5, 13, 29, 61} or q >= 89 for q in small)]
    return rows


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert full_tuples(5) == ([], 9, 1686)
    tuples, visited, endpoint = full_tuples(4)
    assert (len(tuples), visited, endpoint) == (482, 854, 267392)
    assert all(len(t) == 3 and t[-1] <= endpoint < TUPLE_SCREEN for t in tuples)
    singles = [x for x, in first_bases(2, 1)]
    pairs = first_bases(3, 2)
    assert (len(singles), max(singles), len(pairs), max(y for _, y in pairs)) == (28, 389, 696, 5039)
    print('Five large primes are impossible. Four leave 482 complete triples; '
          'three leave 696 prefixes, and two allow 28 next bases.', flush=True)
    # Open up to 8,7,6,5 small labels for <=1, exactly 2,3,4 large
    # primes respectively. If t<=9, the number of remaining label
    # doublings is at most 10,11,12,13 in the four cases.
    height = max(fmpz(SCALE * LARGE**6)**1024,
                 fmpz(SCALE * max(singles) * LARGE**4)**2048,
                 fmpz(SCALE * max(x*y for x, y in pairs) * LARGE**2)**4096)
    four_height = fmpz(SCALE * max(map(prod, tuples)))**8192
    characters = character_moduli(prime_flags(1000), count=128)
    assert characters[0][0] == 3
    with TemporaryDirectory() as temp:
        work = Path(temp)
        scanner, checker = work / 'scan', work / 'characters'
        for source, binary in [('five_thirds_component_factors.cpp', scanner),
                               ('five_thirds_five_character_pairs.cpp', checker)]:
            run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                 Path(__file__).with_name(source), '-o', binary], check=True)
        bases = {29, 61, 21491, 973001, 9431, 39577763, *singles, *(p for row in pairs for p in row)}
        rows = large_prime_rows(scanner, bases, height, characters)
        verify_low(singles, rows)
        while True:
            comparisons, missing = four_source_choices(pairs, rows)
            if not missing:
                break
            rows.update(large_prime_rows(scanner, missing, height, characters))
        verify_middle(checker, work, comparisons, rows)
        # In a complete four-large tuple every small base is below 300000.
        # Stripping through 300000 therefore removes all actual small
        # divisors. Any other actual prime output must exceed 10^8.
        four_bases = {29, 61, *(p for row in tuples for p in row)}
        four_rows = scan(scanner, four_bases, TUPLE_SCREEN, four_height, characters, minimum=29)
        verify_four(checker, work, tuples, four_rows)
    print('Every large-prime count is excluded. The least ordinary cofactor prime cannot be 29.')


if __name__ == '__main__':
    verify()
