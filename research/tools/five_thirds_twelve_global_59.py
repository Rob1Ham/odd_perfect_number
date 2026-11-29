"""Exclude 59 as the least ordinary cofactor prime in the twelve-prime branch.

Assume 61*sigma(v)=65*v, v has at most nine distinct prime factors, and
all its bases other than 61 are 5 modulo 6 with exponent 0 or 4 modulo 6.
The length at 61 has a prime divisor equal to 5 modulo 6. With three primes
above 10^8, ordered index bounds leave five tuples. Three even component
vectors in each tuple are independent, while the even subspace on three
prime labels has dimension at most two. Smaller large-prime counts are
excluded by two or three independent component vectors.

Run with python-flint and a C++17 compiler.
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


FIXED = (59, 61)


def index_tuples(large_count):
    """Reserve large_count primes and bound all remaining ordered positions."""
    visited = 0
    largest_endpoint = 0
    survivors = []

    def visit(prefix, lower, upper, slots):
        nonlocal visited, largest_endpoint
        visited += 1
        if lower > TARGET:
            return
        if upper >= TARGET:
            survivors.append((prefix, slots))
            return
        if not slots:
            return
        # If p is the next base, H(p)^slots <= p/(p-slots). Possible
        # completions with unused slots satisfy the same upper bound.
        endpoint = int(slots * TARGET / (TARGET - upper))
        largest_endpoint = max(largest_endpoint, endpoint)
        after = prefix[-1] if prefix else 59
        for p in range(after + 6, endpoint + 1, 6):
            if fmpz(p).is_prime():
                visit((*prefix, p), lower * index(p), upper * limit(p), slots - 1)

    visit((), prod(map(index, FIXED)), prod(map(limit, FIXED)) * limit(LARGE)**large_count,
          7 - large_count)
    return survivors, visited, largest_endpoint


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert index_tuples(4) == ([], 71, 279)
    survivors, visited, endpoint = index_tuples(3)
    expected = [(71, 83, 281, y) for y in (53759, 53777, 53783, 53813, 53819)]
    assert survivors == [(row, 0) for row in expected]
    assert (visited, endpoint) == (11658, 53825)
    print(f'Four large primes yield no tuple. Three leave {len(survivors)} full '
          f'tuples after {visited} prefixes, maximum endpoint {endpoint}.', flush=True)

    # With exactly two large primes, at least one further small base exists.
    # Its largest possible index contribution, together with the four after
    # it, decreases as the first of these five bases increases.
    upper = prod(map(limit, FIXED)) * limit(LARGE)**2
    assert upper < TARGET
    ordered = list(islice(next_primes(59), 13))
    next_choices = ordered[:8]
    assert next_choices == [71, 83, 89, 101, 107, 113, 131, 137]
    assert upper * prod(map(limit, ordered[8:13])) < TARGET
    assert all(upper * prod(map(limit, ordered[i:i+5])) > TARGET for i in range(8))

    # Open up to eight, seven or six small labels for <=1, exactly 2 or
    # exactly 3 large primes. On supports of size t<=9 these bounds leave
    # at most 10, 11 or 12 doublings in the component-height estimate.
    scale = 1170 * prod(FIXED)
    height = max(fmpz(scale * LARGE**6)**1024,
                 fmpz(scale * max(next_choices) * LARGE**4)**2048,
                 fmpz(scale * max(map(prod, expected)))**4096)
    replacements = {61: (5, 131, 21491), 131: (5, 61, 973001)}
    for p, factors in replacements.items():
        assert (p**5 - 1) // (p - 1) == prod(factors)
        assert all(fmpz(q).is_prime() for q in factors)
    characters = character_moduli(prime_flags(1000), count=128)
    assert characters[0][0] == 3
    with TemporaryDirectory() as directory:
        scanner = Path(directory) / 'factors'
        run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
             Path(__file__).with_name('five_thirds_component_factors.cpp'), '-o', scanner],
            check=True)
        raw = scan(scanner, {*FIXED, *next_choices, 21491, 973001}, LARGE, height, characters,
                   minimum=59)
    # The common scanner allows 41 and 47 independently of its minimum.
    # The scan() helper already discards 47; the least ordinary base is 59.
    rows = {p: [(ell, small, word) for ell, small, word in entries if 41 not in small]
            for p, entries in raw.items()}
    smooth = [(p, ell, small) for p, entries in rows.items()
              for ell, small, word in entries if not word]
    assert smooth == [(p, 5, factors) for p, factors in replacements.items()]
    groups = {p: [word for _, _, word in entries if word] for p, entries in rows.items()}
    assert all(groups.values())

    # The smooth row at 61 supplies 21491. Likewise, if the next ordinary
    # source is 131 and its row smooth, 973001 supplies the third row.
    # These replacement sources are distinct from the other chosen ones.
    pool = [word for p in (*next_choices, 973001) for word in groups[p]]
    for first in (61, 21491):
        assert set(groups[first]).isdisjoint(groups[59])
        independent_selections(groups[first], groups[59], pool, [])
    print('At most one large prime would require two. Exactly two would require three.',
          flush=True)

    # Each tuple fills every remaining place. For each chosen base, pool
    # rows admissible for any of the five tuples. This permits extra row
    # combinations but preserves every actual selection. Each residual
    # exponent vector has even weight because its character modulo 3 is +1
    # and every large prime is 2 modulo 3. Their common even subspace has
    # dimension at most two, and so does its image under all 128 characters.
    allowed = [{5, 13, *FIXED, *prefix} for prefix, _ in survivors]
    even_rows = []
    for p in (59, 71, 83):
        admissible = [(small, word) for _, small, word in rows[p]
                      if any(s.issuperset(small) for s in allowed)]
        # No allowed prime <= LARGE divides any of these components.
        # Phi_ell(p) = 1 mod 3 for odd ell and p = -1 mod 3.
        assert all(not small for small, _ in admissible)
        even_rows.append([word for _, word in admissible])
    assert [len(group) for group in even_rows] == [1378, 1260, 1243]
    assert all(0 < word < 2**127 for group in even_rows for word in group)
    independent_selections(*even_rows, [])
    print('All five tuples require three independent even vectors. '
          'The least ordinary cofactor prime cannot be 59.')


if __name__ == '__main__':
    verify()
