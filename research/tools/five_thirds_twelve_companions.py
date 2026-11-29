"""Bound the least prime outside 41 and 61 in a twelve-prime two-residue cofactor.

Requires python-flint and a C++17 compiler. The lower bound excluding the
companion 47 uses the separate five-source replay. This command checks
the upper end without that prerequisite.
"""

from collections import defaultdict
from fractions import Fraction
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, character_rows, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import TARGET, component_cap, index, limit


def main():
    fixed = (41, 61)
    cutoff = 10**8
    primes = [p for p in range(47, 1000, 6) if fmpz(p).is_prime()]
    upper = prod(limit(p) for p in fixed)
    lower = prod(index(p) for p in fixed)
    assert lower * Fraction(44, 43) > TARGET
    # At least one outsider is needed. Seven places can hold at most the
    # product of the limiting indices of the seven least admissible bases.
    assert upper < TARGET
    top = next(i for i, p in enumerate(primes)
               if upper * prod(map(limit, primes[i:i+7])) < TARGET)
    assert primes[top-1:top+1] == [269, 281]
    candidates = [p for p in primes[:top] if p >= 173]
    assert candidates == [173,179,191,197,227,233,239,251,257,263,269]
    least_four = [p for p in primes if p >= 173][:4]
    assert upper * prod(map(limit, least_four)) * limit(cutoff)**3 < TARGET

    # At most two >cutoff gives up to four additional opening labels <=cutoff.
    # When fewer are available the total support shrinks too.
    height = fmpz(1170 * prod(fixed) * max(candidates) * cutoff**4)**2048
    bases = sorted({*fixed, *candidates, 579281, 9431})
    factors = defaultdict(list)
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'factors'
        source = Path(__file__).with_name('five_thirds_component_factors.cpp')
        run(['c++', '-std=c++17', '-O3', str(source), '-o', str(binary)], check=True)
        args = [str(binary), str(cutoff)]
        for p in bases:
            args.extend(map(str, (p, component_cap(height, p), 173)))
        for line in run(args, capture_output=True, text=True, check=True).stdout.splitlines():
            p, ell, *small = map(int, line.split())
            # The scanner allows 47 in its fixed prefix. Here z >=173
            # is least outside 41,61, so any row requiring 47 is impossible.
            if 47 in small or (p == 61 and ell % 6 != 5):
                continue
            factors[p].append((ell, small))
    characters = character_moduli(prime_flags(1000), count=128)
    assert fmpz(579281).is_prime() and (41**5-1)//40 == 5*579281
    assert fmpz(9431).is_prime() and (173**5-1)//172 == 9431*95531
    for z in candidates:
        replacement = [9431] if z == 173 else []
        groups = {}
        for p in (*fixed, z, 579281, *replacement):
            rows, smooth = character_rows(p, factors[p], (*fixed, z), z, 6, characters)
            expected = {41: [(5, (579281,))], 173: [(5, (9431, 95531))]}.get(p, [])
            assert rows and smooth == expected, (z, p, smooth)
            groups[p] = rows
        # The length at 61 is 5 modulo 6, so it has a prime divisor
        # congruent to 5 modulo 6. The choices above cover every such index.
        for first in [41, 579281]:
            for third in [z, *replacement]:
                independent_selections(groups[61], groups[third], groups[first], [])
        print(f'Least outsider {z} would require three primes above {cutoff}.', flush=True)
    survivors = [p for p in primes[:top] if p < 173]
    print('Possible least outsiders using the upper bound:', survivors)
    return survivors


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()
