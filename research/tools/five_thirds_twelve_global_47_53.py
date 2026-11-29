"""Test 47 and 53 as least ordinary prime in the twelve-prime two-residue family.

Uses exact upper/lower abundancy intervals and quadratic characters of the
actual cyclotomic components. Run with python-flint and a C++17 compiler.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import islice
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import TARGET, index, limit, write_group
from five_thirds_twelve_remaining_companions import scan


D = 10**8
fourth = lru_cache(None)(index)
upper = lru_cache(None)(limit)


def ordinary(after, stop):
    return (q for q in range(after + 6, stop + 1, 6) if fmpz(q).is_prime())


def last_intervals(z, k):
    """Enumerate supports after reserving k large primes, permitting fewer small ones."""
    rows = []
    visits = 0
    highest = 0

    def visit(prefix, lo, hi, slots):
        nonlocal visits, highest
        visits += 1
        if lo > TARGET:
            return
        assert hi < TARGET  # also checks the possibility of no further primes
        if slots == 0:
            return
        # Bernoulli bounds H(x)^slots by x/(x-slots). The endpoint is
        # finite before applying any upper cutoff to the actual prime x.
        end = int(slots * TARGET / (TARGET - hi))
        highest = max(highest, end)
        last = prefix[-1] if prefix else z
        if slots == 1:
            # The actual component is strictly greater than 1+1/x.
            first = max(last + 1, int(lo / (TARGET - lo)) + 1)
            for x in range(first + (5-first) % 6, end+1, 6):
                if fmpz(x).is_prime() and lo*fourth(x) <= TARGET < hi*upper(x):
                    rows.append((*prefix, x))
        else:
            for x in ordinary(last, end):
                visit((*prefix, x), lo*fourth(x), hi*upper(x), slots-1)

    visit((), fourth(61)*fourth(z), upper(61)*upper(z)*upper(D)**k, 7-k)
    return rows, visits, highest


def seconds(z):
    prefix = upper(61)*upper(z)*upper(D)**2
    assert prefix < TARGET
    primes = list(islice(ordinary(z, 400), 20))
    for i in range(len(primes)-4):
        if prefix*prod(upper(p) for p in primes[i:i+5]) <= TARGET:
            return primes[:i]
    raise AssertionError('The upper-index search did not reach its stopping point.')


def compile_tool(work, name):
    binary = work / name
    run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
         Path(__file__).with_name(name+'.cpp'), '-o', binary], check=True)
    return binary


def verify(z, work, scanner, checker):
    # Reserving any four large primes suffices; the remaining places may
    # include another large prime. The inequalities impose their own bounds.
    no_four, visited, ceiling = last_intervals(z, 4)
    assert not no_four
    tuples, visited3, ceiling3 = last_intervals(z, 3)
    assert len(tuples) == {47:5420, 53:63}[z]
    print(f'{z}: at least four large primes fail in {visited} prefixes, cutoff {ceiling}. '
          f'Three leave {len(tuples)} tuples in {visited3} prefixes, cutoff {ceiling3}.', flush=True)

    # Retaining t-1 or t-2 small primes leaves at most 10 or 11 doublings.
    # Every three-large tuple specifies six small bases, leaving at most 12.
    next_primes = seconds(z)
    height = max(fmpz(1170*61*z*D**6)**1024,
                 fmpz(1170*61*z*max(next_primes)*D**4)**2048,
                 fmpz(1170*61*z*max(map(prod, tuples)))**4096)
    batches = defaultdict(list)
    for row in tuples:
        batches[row[0]].append(row)
    seconds_by_batch = {x: sorted({row[1] for row in batch}) for x, batch in batches.items()}
    source_bases = {61, z, *next_primes, *batches, *set().union(*seconds_by_batch.values())}
    # Smooth length-five cases force a second prime source. Additional
    # sources are only used if their exact factorization demands them.
    chars = character_moduli(prime_flags(1000), count=128)
    excluded = (41, 47) if z == 53 else (41,)
    raw = scan(scanner, source_bases, D, height, chars, minimum=z, excluded=excluded)
    # The factor 47 is permitted exactly in the least-47 branch. This
    # real row would disappear if the companion scanner's default were used.
    co = 35717776412461579780294661897628959210459
    assert (83**23-1)//82 == 47*co and fmpz(co).is_prime()
    assert any(n == 23 and small == (47,) and vec for n, small, vec in raw[83]) == (z == 47)
    replacements = {}
    for p in sorted(source_bases):
        for ell, small, vec in raw[p]:
            if vec:
                continue
            # Each listed q is an actual divisor. Pick an additional source
            # disjoint from every other original source in a rank comparison.
            fresh = [q for q in small if q not in {5, 13} | source_bases]
            assert fresh, (z, p, ell, small)
            alt = max(fresh)
            assert fmpz(alt).is_prime() and pow(p, ell, (p-1)*alt) == 1
            replacements[p,ell] = alt
    alternatives = set(replacements.values())
    assert len(alternatives) == len(replacements)
    if alternatives:
        raw.update(scan(scanner, alternatives, D, height, chars, minimum=z, excluded=excluded))
    print(f'{z}: smooth component replacements {replacements}.', flush=True)

    def group(p, allowed):
        rows = set()
        for ell, small, vec in raw[p]:
            if allowed is not None and not set(small) <= allowed:
                continue
            if vec:
                rows.add(vec)
            else:
                alt = replacements[p,ell]
                assert alt in small and alt not in source_bases
                assert all(v for _, _, v in raw[alt])
                rows.update(v for _, qs, v in raw[alt] if allowed is None or set(qs) <= allowed)
        assert rows
        return rows

    primary, least = group(61, None), group(z, None)
    assert primary.isdisjoint(least)
    other = set().union(*(group(x, None) for x in next_primes))
    independent_selections(primary, least, other, [])
    print(f'{z}: zero or one large prime fails the two-source test; exactly two force '
          f'a second base in {next_primes} and fail the three-source test.', flush=True)

    for x, batch in sorted(batches.items()):
        allowed = {5, 13, 61, z, *set().union(*batch)}
        ys = seconds_by_batch[x]
        # Allow the union of all small factors across a batch. Independent
        # choices from these supersets include the rows of every real tuple.
        groups = [group(p, allowed) for p in (61, z, x)]
        groups.append(set().union(*(group(y, allowed) for y in ys)))
        paths = [work/str(i) for i in range(4)]
        for path, vectors in zip(paths, groups):
            write_group(path, vectors)
        run([checker, *paths], check=True)
        print(f'{z},{x}: four independent rows across {len(batch)} complete supports.', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner = compile_tool(work, 'five_thirds_component_factors')
        checker = compile_tool(work, 'five_thirds_character_pairs')
        for z in (53, 47):
            verify(z, work, scanner, checker)


if __name__ == '__main__':
    main()
