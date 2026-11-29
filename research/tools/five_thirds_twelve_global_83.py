"""Exclude 83 as the least cofactor prime outside 61 in the twelve-prime branch.

Assume 61*sigma(v)=65*v, at most nine primes divide v, and 61 is its only
prime equal to one modulo three. Count primes above 10^8. Ordered index
bounds rule out four, and leave four possible small-prime pairs when there
are three. Component characters exclude counts of zero through three.
Requires python-flint and a C++17 compiler.
"""

from itertools import islice
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import TARGET, limit, write_group
from five_thirds_twelve_remaining_companions import scan


LARGE = 10**8
BASES = (61, 83)


def next_primes(after):
    """Yield the eligible ordinary primes in increasing order."""
    for q in range(after + 6, LARGE + 1, 6):
        if fmpz(q).is_prime():
            yield q


def possible_prefixes(large_count, length):
    small_slots = 7 - large_count
    upper = prod(map(limit, BASES)) * limit(LARGE)**large_count
    # Without at least 'length' further small primes the target is out of reach.
    assert upper * prod(map(limit, islice(next_primes(83), length - 1))) < TARGET
    prefixes = []

    def extend(prefix, last, current):
        remaining = small_slots - len(prefix)
        for q in next_primes(last):
            choices = [q, *islice(next_primes(q), remaining - 1)]
            assert len(choices) == remaining
            # Replacing each remaining small prime by the smallest possible
            # one gives an upper bound even when some of the slots are unused.
            if current * prod(map(limit, choices)) <= TARGET:
                return
            row = (*prefix, q)
            if len(row) == length:
                prefixes.append(row)
            else:
                extend(row, q, current * limit(q))
        raise AssertionError('Expected the ordered index bound to cut off this branch.')

    extend((), 83, upper)
    return prefixes


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    # With four large primes, the other three places can contribute at most
    # the limits at 89,101,107. Additional large primes only decrease this cap.
    first_three = list(islice(next_primes(83), 3))
    assert first_three == [89, 101, 107]
    assert prod(map(limit, (*BASES, *first_three))) * limit(LARGE)**4 < TARGET
    singles = [q for (q,) in possible_prefixes(2, 1)]
    pairs = possible_prefixes(3, 2)
    assert singles == [89, 101, 107, 113]
    assert pairs == [(89, 101), (89, 107), (89, 113), (101, 107)]
    print(f'Two large primes require a next prime in {singles}. '
          f'Three require one of the next-prime pairs {pairs}.', flush=True)

    # Retain up to eight, seven or six small opening labels, respectively.
    # At support t<=9 and k large primes this leaves at most t+k doublings.
    scale = 1170 * prod(BASES)
    height = max(
        fmpz(scale * LARGE**6)**1024,
        fmpz(scale * max(singles) * LARGE**4)**2048,
        fmpz(scale * max(map(prod, pairs)) * LARGE**2)**4096,
    )
    assert (61**5 - 1) // 60 == 5 * 131 * 21491 and fmpz(21491).is_prime()
    characters = character_moduli(prime_flags(1000), count=128)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        scanner = work / 'factors'
        checker = work / 'compare'
        for filename, binary in [('five_thirds_component_factors.cpp', scanner),
                                 ('five_thirds_character_pairs.cpp', checker)]:
            run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                 Path(__file__).with_name(filename), '-o', binary], check=True)
        raw = scan(scanner, {*BASES, *singles, 21491}, LARGE, height, characters, minimum=83)
        groups = {}
        smooth = []
        for p, rows in raw.items():
            vectors = []
            for ell, small, vector in rows:
                # The underlying scanner also permits 41; here 83 is least.
                if 41 in small:
                    continue
                if vector:
                    vectors.append(vector)
                else:
                    smooth.append((p, ell, small))
            assert vectors
            groups[p] = vectors
            write_group(work / str(p), vectors)
        assert smooth == [(61, 5, (5, 131, 21491))]

        pooled = [v for p in singles for v in groups[p]]
        pair_files = [work / str(p) for pair in pairs for p in pair]
        # A nonsmooth row contributes its quadratic character vector. If
        # the chosen row at 61 is smooth, 21491 is forced and is distinct
        # from every selected small source below. Its rows are all nonsmooth.
        for source in (61, 21491):
            assert set(groups[source]).isdisjoint(groups[83])
            independent_selections(groups[source], groups[83], pooled, [])
            run([checker, work / str(source), work / '83', *pair_files], check=True)
    print('Counts of at most one, exactly two, and exactly three large primes '
          'require at least two, three, and four, respectively. The least '
          'ordinary cofactor prime cannot be 83.')


if __name__ == '__main__':
    verify()
