"""Exclude 71 as the least ordinary cofactor prime in the twelve-prime two-residue branch.

The cofactor v has index 65/61, at most nine prime factors, and 61 is its
only prime equal to one modulo three. Three primes above 10^8 leave room
for at most four small bases other than 61 and 71. Every such index interval
misses the target. The remaining cases require more large primes than they
permit. Run with python-flint and a C++17 compiler.
"""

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


FIXED = (61, 71)


def exclude_three_large():
    largest_endpoint = 0
    visited = 0

    def visit(after, lower, upper, slots):
        nonlocal largest_endpoint, visited
        visited += 1
        if lower > TARGET:
            return
        # This also tests a completed support at every depth.
        assert upper < TARGET, f'Index interval survives after {after} with {slots} unused places'
        if not slots:
            return
        # If p is the next base, H(p)^slots <= p/(p-slots) by Bernoulli.
        endpoint = int(slots * TARGET / (TARGET - upper))
        largest_endpoint = max(endpoint, largest_endpoint)
        for p in range(after + 6, endpoint + 1, 6):
            if fmpz(p).is_prime():
                visit(p, lower * index(p), upper * limit(p), slots - 1)

    visit(71, prod(map(index, FIXED)), prod(map(limit, FIXED)) * limit(LARGE)**3, 4)
    assert (visited, largest_endpoint) == (704, 2043)
    print(f'After reserving three large primes no index interval survives '
          f'({visited} prefixes, maximum endpoint {largest_endpoint}).', flush=True)


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    exclude_three_large()
    # When exactly two primes exceed LARGE, there must be a further small
    # prime. With none, the two fixed and two large factors fall short.
    upper = prod(map(limit, FIXED)) * limit(LARGE)**2
    assert upper < TARGET
    ordered = list(islice(next_primes(71), 11))
    second = ordered[:6]
    assert second == [83, 89, 101, 107, 113, 131]
    # After reserving two large primes at most five small places remain.
    assert upper * prod(map(limit, ordered[6:11])) < TARGET
    assert all(upper * prod(map(limit, ordered[i:i+5])) > TARGET for i in range(6))

    # With <=1 large prime, retain the fixed bases and up to six other
    # small ones. With exactly two, also retain the second ordinary base
    # and up to four other small ones. At support t<=9, the number of
    # remaining label doublings is at most t+1 or t+2 respectively.
    scale = 1170 * prod(FIXED)
    height = max(fmpz(scale * LARGE**6)**1024,
                 fmpz(scale * max(second) * LARGE**4)**2048)
    replacements = {61: (5, 131, 21491), 131: (5, 61, 973001)}
    for p, factors in replacements.items():
        assert (p**5 - 1) // (p - 1) == prod(factors)
        assert all(fmpz(q).is_prime() for q in factors)
    characters = character_moduli(prime_flags(1000), count=128)
    with TemporaryDirectory() as directory:
        scanner = Path(directory) / 'factors'
        source = Path(__file__).with_name('five_thirds_component_factors.cpp')
        run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror', source, '-o', scanner],
            check=True)
        raw = scan(scanner, {*FIXED, *second, 21491, 973001}, LARGE, height, characters, minimum=71)
    groups = {}
    smooth = []
    for p, rows in raw.items():
        vectors = []
        for ell, small, vector in rows:
            # The common scanner permits 41, but it is below the assumed least 71.
            if 41 in small:
                continue
            if vector:
                vectors.append(vector)
            else:
                smooth.append((p, ell, small))
        assert vectors
        groups[p] = vectors
    assert smooth == [(p, 5, factors) for p, factors in replacements.items()]

    # No second ordinary prime is assumed in the zero- or one-large case.
    # In the two-large case, pool the six possible second source groups.
    # The only smooth row at 131 supplies the distinct third source 973001.
    pool = [v for p in (*second, 973001) for v in groups[p]]
    for first in (61, 21491):
        assert set(groups[first]).isdisjoint(groups[71])
        independent_selections(groups[first], groups[71], pool, [])
    print('At most one large prime would require two independent components. '
          'Exactly two would require three. The least ordinary prime cannot be 71.')


if __name__ == '__main__':
    verify()
