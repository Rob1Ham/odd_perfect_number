"""Check whether the components at 41, 47 and 61 alone exclude all 544 small-prime pairs.

The 544-pair prerequisite can be replayed with five_thirds_twelve_pairs.py.
Requires python-flint and a C++17 compiler. The two final exact gcds use
products with hundreds of millions of bits.
"""

from collections import Counter, defaultdict
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_fixed import balanced_product, prime_flags
from five_thirds_twelve_pairs import CUTOFF, FIXED, component_cap, possible_pairs


LARGE = 10**8
FERMAT = {(41, 653): 782, (47, 1103): 304}
OUTGOING = {(41, 4561): {4: 31, 6: 71}, (41, 8293): {4: 1210411},
            (47, 7699): {4: 11}}


def exclude_single_prime(r, p, ell, height, flags):
    """Test the case r=t^a for one allowed prime t > LARGE."""
    # If a>1, some prime j divides a. The size of t bounds j. An actual
    # nonzero j-th power modulo prime m=1 mod j has r^((m-1)/j)=1 mod m.
    for j in range(2, r.bit_length() // 26 + 1):
        if not flags[j]:
            continue
        for m in range(j + 1, len(flags), j):
            if flags[m] and r % m and pow(int(r % m), (m - 1) // j, m) != 1:
                break
        else:
            raise AssertionError(f'Missing non-power witness at {p}, {ell}, degree {j}')
    # We are left with r itself prime. It must occur with exponent >=4,
    # and 18*r^(2e) <= height for every actual component exponent e.
    if 18 * r**8 > height:
        return 'height'
    if (p, ell) in FERMAT:
        residue = pow(fmpz(2), r-1, r)
        assert residue != 1 and residue % 1009 == FERMAT[p, ell]
        return 'Fermat'
    outputs = OUTGOING[p, ell]
    for e in range(4, max(outputs) + 7, 2):
        if e % 6 in (0, 4) and 18 * r**(2*e) <= height:
            q = outputs[e]
            assert flags[q] and q not in {5, 13, *FIXED} and (q % 3 == 1 or q < 1277)
            assert sum(pow(int(r % q), j, q) for j in range(e+1)) % q == 0
    assert 18 * r**(2*(max(outputs)+6)) > height
    return 'forbidden factor'


def main():
    flags = prime_flags(CUTOFF)
    primes = [p for p in range(5, CUTOFF, 6) if flags[p]]
    pairs = possible_pairs([p for p in primes if 1277 <= p <= 3824], primes, [LARGE]*4, 10)
    assert len(pairs) == 544
    height = fmpz(1170 * prod(FIXED) * max(x for x, _ in pairs) * max(y for _, y in pairs))**8192
    valid = {frozenset()}
    for x, y in pairs:
        valid.update((frozenset({x}), frozenset({y}), frozenset({x,y})))
    groups = defaultdict(list)
    weak = Counter()
    with TemporaryDirectory() as tmp:
        binary = Path(tmp) / 'factors'
        source = Path(__file__).with_name('five_thirds_component_factors.cpp')
        run(['c++', '-std=c++17', '-O3', str(source), '-o', str(binary)], check=True)
        args = [str(binary), str(LARGE)]
        for p in FIXED:
            args.extend(map(str, (p, component_cap(height, p), 1277)))
        for line in run(args, capture_output=True, text=True, check=True).stdout.splitlines():
            p, ell, *small = map(int, line.split())
            if frozenset(small) - {5, 13, *FIXED} not in valid:
                continue
            r = (fmpz(p)**ell - 1) // (p-1)
            for q in small:
                assert r % q == 0
                while r % q == 0:
                    r //= q
            assert r > 1
            if p != 61 and (r % 3 != 1 or r.is_square()):
                weak[exclude_single_prime(r, p, ell, height, flags)] += 1
            groups[p].append(r)
    assert [len(groups[p]) for p in FIXED] == [2513,2391,2323]
    assert weak == {'height': 8, 'Fermat': 2, 'forbidden factor': 3}
    print(f'Each actual choice at 41 and 47 needs two distinct primes above {LARGE}.', flush=True)
    a, b, c = (balanced_product(groups.pop(p)) for p in FIXED)
    print('Aggregate bit lengths:', a.bit_length(), b.bit_length(), c.bit_length(), flush=True)
    assert a.gcd(b) == 1
    print('All residuals at 41 are coprime to all residuals at 47.', flush=True)
    assert (a*b).gcd(c) == 1
    print('The three sources require five distinct large primes in four positions.', flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()
