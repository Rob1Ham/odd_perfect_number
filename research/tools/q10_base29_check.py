"""Replay the distinct-prime region of Ochem–Zelinsky Question 10.

Supply Cremona's allcurves directory from the revision below. The default
reads the first five files for 48*p*r < 50000. With --full it checks all 50
files and all eligible pairs with 48*p*r < 500000. Equality at either bound
is impossible since neither bound is divisible by 48.
https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allcurves

The external input is the completeness of the catalogue of minimal models.
For z = x²+x+1 = p^a*r, the integral model Y²=X³+(2x+1)X²+zX has
Δ = -48*z² and c₄ = 16*(z-3). At 2 and 3 the valuations of Δ are
4 and 1, proving local minimality and bounding the conductor exponents
by Ogg's formula. At each of p,r the unit c₄ gives multiplicative
reduction. Hence the conductor is 3*p*r times a divisor of 16.
"""

import argparse
from collections import Counter, defaultdict
from hashlib import sha1, sha256
from itertools import combinations
from math import isqrt
from pathlib import Path


CATALOGUE_TREE = '2ab5fe8bc9b78a5c7ec3d9060a3dc74b771ad037'
SMALL_LIMIT = 50000
FULL_LIMIT = 500000
SMALL_MAX_C4 = 545342256400
DIGESTS = (
    '259f3846329395b371e8079c77a6f1097adaebc98a054974573e241416efa968',
    '8cb6f95c0a42e8ae575350e761b80870a64d3b9bb3bab698341b03b4b0cac1db',
    '3a2863d2b9a9f7e422dd237d265f203c6bfe4b0a9bfb61610248b31447a86378',
    '693409b3d8099268df7c454cc33ba690dfd2eab4fb06c3a4326b6b8234d7fc6e',
    '53c60910cc04de5de37372795d9ad79a9c2551364802f6a808242d3b5543139f',
)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def git_object_hash(kind, data):
    header = kind + b' ' + str(len(data)).encode() + b'\0'
    return sha1(header + data).digest()


def catalogue(directory, supports, limit):
    by_conductor = {3*p*r*2**i: (p, r) for p, r in supports for i in range(5)}
    counts = Counter()
    maxima = {}
    tree_entries = []
    rows_scanned = 0
    for index in range(limit // 10000):
        start = 10000 * index
        path = directory / f'allcurves.{start:05d}-{start+9999:05d}'
        data = path.read_bytes()
        if index < len(DIGESTS) and sha256(data).hexdigest() != DIGESTS[index]:
            raise ValueError(f'Unexpected catalogue digest in {path}')
        if limit == FULL_LIMIT:
            tree_entries.append(b'100644 ' + path.name.encode() + b'\0' + git_object_hash(b'blob', data))
        for row in data.splitlines():
            rows_scanned += 1
            conductor, _, _, coeffs, _, _ = row.split()
            conductor = int(conductor)
            if conductor not in by_conductor:
                continue
            a1, a2, a3, a4, _ = map(int, coeffs[1:-1].split(b','))
            c4 = (a1*a1 + 4*a2)**2 - 24*(a1*a3 + 2*a4)
            counts[conductor] += 1
            pair = by_conductor[conductor]
            maxima[pair] = max(c4, maxima.get(pair, c4))
    if limit == FULL_LIMIT:
        # Git orders these ordinary files by their names in bytewise order.
        tree = b''.join(sorted(tree_entries))
        if git_object_hash(b'tree', tree).hex() != CATALOGUE_TREE:
            raise ValueError('The full directory differs from the pinned allcurves Git tree')
    return counts, maxima, rows_scanned


def check(directory, full=False):
    limit = FULL_LIMIT if full else SMALL_LIMIT
    # The smallest eligible prime is 7, so no eligible partner exceeds this bound.
    largest = (limit - 1) // (48 * 7)
    primes = [p for p in range(7, largest + 1, 3) if is_prime(p)]
    supports = [(p, r) for p, r in combinations(primes, 2) if 48*p*r < limit]
    counts, maxima, rows_scanned = catalogue(directory, supports, limit)
    assert len(maxima) == len(supports)
    assert [counts[2613*2**i] for i in range(5)] == [2, 9, 4, 7, 22]
    assert maxima[13, 67] == 1095206800

    roots = defaultdict(list)
    checks = 0
    last_exponent = {}
    for pair in supports:
        for p, r in (pair, pair[::-1]):
            a, z = 1, p*r
            while 16*(z - 3) <= maxima[pair]:
                checks += 1
                d = 4*z - 3
                t = isqrt(d)
                if t*t == d:
                    x = (t - 1) // 2
                    assert x*x+x+1 == z
                    roots[p, r].append((a, x))
                a, z = a + 1, z*p
            last_exponent[p, r] = a-1

    higher = sorted((p, r, a, x) for (p, r), hits in roots.items() for a, x in hits if a > 1)
    prime_inputs = sorted({x for hits in roots.values() for a, x in hits if is_prime(x)})
    small_higher = [(7, 19, 2, 30), (7, 109, 5, 1353), (19, 13, 2, 68)]
    if full:
        assert rows_scanned == 3064705 and len(supports) == 321
        assert sum(counts.values()) == 22074 and max(maxima.values()) == 8930659254345232
        assert checks == 2413 and len(higher) == 17
        assert all(hit in higher for hit in small_higher)
        assert prime_inputs == [11, 23, 29, 47, 53, 83, 521, 2819]
        assert [(p, r, a, x) for p, r, a, x in higher if is_prime(x)] == [
            (19, 61, 4, 2819), (31, 283, 2, 521)]
    else:
        assert len(supports) == 25 and sum(counts.values()) == 2682
        assert max(maxima.values()) == SMALL_MAX_C4 and checks == 266
        assert higher == small_higher and prime_inputs == [11, 23, 29]
    # Question 10 needs two different prime inputs sharing the same output support.
    for p, r in supports:
        hits = roots[p, r] + roots[r, p]
        assert len({x for _, x in hits if is_prime(x)}) <= 1
    assert roots[13, 67] == roots[67, 13] == [(1, 29)]
    assert (last_exponent[13, 67], last_exponent[67, 13]) == (5, 3)
    print(f'{len(supports)} unordered supports, {rows_scanned} catalogue rows, '
          f'{sum(counts.values())} relevant rows, {checks} discriminants, '
          f'maximum c4 {max(maxima.values())}.')
    print(f'Prime inputs: {prime_inputs}. Higher-exponent integer hits (p,r,a,x): {higher}.')
    print('Every support admits at most one distinct prime input in the two orientations.')
    print('At y=29 the 44 curves give c4 <= 1095206800. '
          'The only input in either order is x=29, a=1.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so arithmetic assertions are enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('catalogue_dir', type=Path)
    parser.add_argument('--full', action='store_true', help='verify all 50 files below conductor 500000')
    args = parser.parse_args()
    check(args.catalogue_dir, args.full)
