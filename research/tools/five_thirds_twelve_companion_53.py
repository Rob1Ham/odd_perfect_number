"""Exclude 53 as the least prime outside 41 and 61 in the two-residue cofactor.

Assume 61*sigma(v)=65*v, at most nine distinct prime divisors of v, and
only 61 congruent to one modulo three. All component exponents are at least
four. The replay splits by the number of prime divisors above 10^8. It uses
exact rational bounds to constrain the smaller primes and tests quadratic
characters of the resulting divisor-sum components.

Run with ordinary Python, python-flint, and a C++17 compiler.
"""

from bisect import bisect_right
from collections import defaultdict
from functools import lru_cache
from itertools import product
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import TARGET, index, limit, write_group
from five_thirds_twelve_remaining_companions import scan, select_groups

D = 10**8
FIXED = (41, 53, 61)
KNOWN = {5, 13, *FIXED}


def terminal_intervals(large):
    """Necessary inclusive intervals for the last prime, or an absent last prime."""
    intervals = {}
    optional = set()
    lo = prod(index(p) for p in FIXED)
    hi = prod(limit(p) for p in FIXED) * limit(D) ** large

    def visit(prefix, low, high, slots):
        if low >= TARGET:
            return
        if high >= TARGET:
            # With an unused position we can admit an arbitrarily large last
            # prime up to D, or no last prime in the lower-support case.
            assert slots == 1, (prefix, slots)
            optional.add(prefix)
        # For next prime p and k slots, Bernoulli gives H(p)^k <= p/(p-k).
        # Thus the current upper index U requires p <= k*T/(T-U) when U<T.
        endpoint = min(D, int(slots * TARGET / (TARGET - high))) if high < TARGET else D
        if slots == 1:
            # The last factor exceeds 1+1/p, so p must exceed L/(T-L).
            # Rounding down leaves a conservative inclusive lower endpoint.
            start = max(prefix[-1] + 6, int(low / (TARGET - low)))
            if start <= endpoint:
                intervals[prefix] = (start, endpoint)
            return
        for q in range(prefix[-1] + 6, endpoint + 1, 6):
            if fmpz(q).is_prime():
                visit((*prefix, q), low * index(q), high * limit(q), slots - 1)

    visit((53,), lo, hi, 6 - large)
    return intervals, optional


def possible_four_large(intervals):
    pairs = []
    for (_, x), (low, high) in intervals.items():
        for y in range(low + (5 - low) % 6, high + 1, 6):
            if not fmpz(y).is_prime():
                continue
            bases = (*FIXED, x, y)
            if (
                prod(index(p) for p in bases)
                <= TARGET
                <= prod(limit(p) for p in bases) * limit(D) ** 4
            ):
                pairs.append((x, y))
    return pairs


class SmallOutputs:
    """Test required outputs at fixed x using the saved intervals for the last prime."""

    def __init__(self, intervals, optional):
        self.by_x = defaultdict(dict)
        for (_, x, y), span in intervals.items():
            self.by_x[x][y] = span
        for _, x, y in optional:
            self.by_x[x].setdefault(y, None)
        self.merged = {}
        for x, rows in self.by_x.items():
            spans = []
            for lo, hi in sorted(v for v in rows.values() if v):
                if spans and lo <= spans[-1][1] + 1:
                    spans[-1] = (spans[-1][0], max(hi, spans[-1][1]))
                else:
                    spans.append((lo, hi))
            self.merged[x] = spans

    @lru_cache(maxsize=None)
    def accepts(self, x, required):
        if x is None:
            return any(self.accepts(q, required) for q in self.by_x)
        extra = [q for q in required if q != x]
        ys = self.by_x[x]
        if not extra:
            return True
        if len(extra) == 1:
            q = extra[0]
            if q in ys:
                return True
            spans = self.merged[x]
            i = bisect_right(spans, (q, D + 1)) - 1
            return i >= 0 and q <= spans[i][1]
        if len(extra) == 2:
            y, t = extra
            span = ys.get(y)
            return span is not None and span[0] <= t <= span[1]
        return False


def bounds():
    intervals, optional = terminal_intervals(3)
    assert len(intervals) == 4800
    support = SmallOutputs(intervals, optional)
    four, short = terminal_intervals(4)
    assert not short
    pairs = possible_four_large(four)
    five, short = terminal_intervals(5)
    assert prod(limit(p) for p in FIXED) * limit(D) ** 6 < TARGET
    assert not short and five == {(53,): (307, 308)}
    assert all(q % 6 != 5 or not fmpz(q).is_prime() for q in range(307, 309))
    assert optional == {(53, 311, y) for y in (44087, 44111, 44123, 44129)}
    assert pairs == [(311, y) for y in (44087, 44111, 44123, 44129, 44159)]
    assert len(support.by_x) == 47
    low = fmpz(1170 * prod(FIXED) * D**4) ** 2048
    # In the lower-support case with only x,y present, at most eight primes
    # and five openings leave at most eleven rather than twelve doublings.
    opening = max(x * y * hi for (_, x, y), (_, hi) in intervals.items())
    opening = max(opening, max(x * y * D for _, x, y in optional))
    three = fmpz(1170 * prod(FIXED) * opening) ** 4096
    four = fmpz(1170 * prod(FIXED) * max(x * y for x, y in pairs)) ** 8192
    return support, pairs, max(low, three, four)


def three_sources(raw):
    # At most two large primes allow up to four more small opening labels
    # besides 41, 53, 61. If fewer exist the support falls as well.
    expected = [(41, 5, (5, 579281)), (61, 5, (5, 131, 21491))]
    for p, n, factors in expected:
        assert all(fmpz(q).is_prime() for q in factors)
        assert (p**n - 1) // (p - 1) == prod(factors)
    groups, smooth = select_groups(
        raw, (*FIXED, 579281, 21491), 53, lambda _p, required: len(required) <= 6
    )
    assert smooth == expected
    for first, second in product((41, 579281), (61, 21491)):
        independent_selections(groups[first], groups[second], groups[53], [])
    print('At least three cofactor primes exceed 10^8.', flush=True)


def check_four(groups, binary, work):
    """Any nonempty selection from these four groups has nonzero XOR."""
    paths = []
    for i, rows in enumerate(sorted((sorted(set(g)) for g in groups), key=len)):
        assert rows and 0 not in rows
        path = work / f'group_{i}'
        write_group(path, rows)
        paths.append(path)
    run([binary, *paths], check=True)


def exactly_three(raw, support, binary, work):
    # The fourth source must be an actual second prime x. Other sources may
    # use any interval which admits all their required small prime factors.
    def accepts(p, required):
        return support.accepts(p if p in support.by_x else None, required)

    groups, smooth = select_groups(raw, (*FIXED, 579281, *support.by_x), 53, accepts)
    assert smooth == [(41, 5, (5, 579281))], smooth
    pool = [v for x in support.by_x for v in groups[x]]
    for first in (41, 579281):
        check_four([groups[first], groups[61], groups[53], pool], binary, work)
    print(
        f'The {len(support.by_x)} possible second primes together force four large primes.',
        flush=True,
    )


def exactly_four(raw, pairs, binary, work):
    # This forbidden prime can never divide 65v. Thus index 13 at 311 is
    # unavailable even though its other small factor, 53, is compulsory.
    q = 79469256567559
    assert fmpz(q).is_prime() and q % 3 == 1 and q != 61 and 65 % q
    assert pow(311, 13, q) == 1 and 311 % q != 1
    bit = 1 << 127
    for x, y in pairs:
        groups = {}
        allowed = {x, y}
        for p in (*FIXED, x, y):
            rows = []
            for n, small, v in raw[p]:
                if (p, n) == (311, 13) or not (set(small) - KNOWN <= allowed):
                    continue
                assert v, (p, n, 'a smooth row has no large source')
                rows.append(v)
            assert rows
            groups[p] = rows
        ordinary = [41, 53, x, y]
        # All four even rows would lie in a subspace of dimension at most three.
        check_four([[v for v in groups[p] if not v & bit] for p in ordinary], binary, work)
        odd_count = 0
        for p in ordinary:
            for pin in {v for v in groups[p] if v & bit}:
                # The fixed odd row spans the parity quotient. Add it to
                # each other odd row to place all four in the even subspace.
                adjusted = [
                    [v ^ pin if v & bit else v for v in rows]
                    for base, rows in groups.items()
                    if base != p
                ]
                check_four(adjusted, binary, work)
                odd_count += 1
        print(
            f'Pair {x}, {y}: four ordinary even rows and {odd_count} fixed odd choices '
            'all contradict four large primes.',
            flush=True,
        )


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    support, pairs, height = bounds()
    bases = {*FIXED, 579281, 21491, *support.by_x, *(y for _, y in pairs)}
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner = work / 'factors'
        checker = work / 'four_characters'
        for stem, executable in [
            ('five_thirds_component_factors.cpp', scanner),
            ('five_thirds_character_pairs.cpp', checker),
        ]:
            run(
                [
                    'c++',
                    '-std=c++17',
                    '-O3',
                    str(Path(__file__).with_name(stem)),
                    '-o',
                    str(executable),
                ],
                check=True,
            )
        characters = character_moduli(prime_flags(1000), count=128)
        raw = scan(scanner, bases, D, height, characters, minimum=53)
        three_sources(raw)
        exactly_three(raw, support, checker, work)
        exactly_four(raw, pairs, checker, work)
    print('53 is excluded as the least cofactor prime outside 41 and 61.', flush=True)


if __name__ == '__main__':
    verify()
