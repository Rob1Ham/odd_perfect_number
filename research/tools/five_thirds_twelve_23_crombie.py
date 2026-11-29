"""Base-23 factors from the GAP FactInt distribution of Jonathan Crombie's tables.

Each pair below is independently checked for primality and exact geometric
divisibility. Rows were selected from the 787 four-large candidate lengths
when the archive had a factor above 10^8 absent from the Ochem--Rao extract.
A prime 1 modulo 3 obstructs every cofactor having 61 as its only prime
in that residue class, regardless of the cofactor's support size. For ordinary prime
outputs this replay uses the previously proved limit of two large factors
in the geometric sum at 23. It strips every small divisor and all powers of
each named prime before applying an exact multiplicity or compositeness test.

Primary source: https://github.com/gap-packages/FactInt/tree/master/tables/brent
The Git blob of brfac23 is bf00ee1a67bc747eecea6fc4db3e20e265d977c2.
See https://gap-packages.github.io/FactInt/doc/chap2.html for table coverage.
Run with python-flint, gmpy2 and a C++17 compiler.
"""
from collections import defaultdict
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

import gmpy2
from flint import fmpz

from five_thirds_twelve_global_47_53 import compile_tool


D = 10**8
DATA = """
1481 1829680717
1747 2414063999
1889 74420766769
1993 103035349661 3136836929531
2003 65237393527
2011 4086677783
2113 3171553837
2129 7418538823
2153 4169017529 17096253899
2207 54675754531
2239 5019085697
2267 2586903987121
2293 2910321461
2371 50603257181
2381 1099583897 25657603619
2531 19358677469
2579 22569480563719
2647 6949550269
2729 3265064101471
2741 10383050533
2833 4167512981
2909 1082625077 9909828491
2917 309811758013
2971 20627480683
3011 159438068527
3019 18903951541
3061 157367746462447
3119 2197422833
3163 12124209169
3313 2852864057
3331 16759933163
3373 13102020487
3539 34244664759451
3557 72281085601
3677 1259659307
3823 1122761579
3863 8203142309
3877 2068961051 51442067549
4129 12568312649
4157 56491044347
4177 9275961140561
4217 1006091861
4273 1788293231
4337 62731261423
4349 2329185233
4483 110416854859
4583 15341931643
4861 1802546299
4889 16867206449
4919 214706036891
4951 242017188187
5011 4449677803
5099 5579244217
5209 242916089281
5281 4291963759
5297 2625352111
5413 11880419923
5519 12441934259
5741 5273028127
5807 2044842139
5851 1296979469
5857 2243957269
5879 12662554699
5923 304413277398701
5939 133649771251
6089 9308936269
6101 58972558849
6133 23898559229
6203 7395365473
6221 10052650763
6277 4680818493839
6301 10034531531
6329 1424746507
6379 355758539573
6529 227871593167
6599 14184906847
6719 70169876501
6841 2260854727
6883 5155587257
6911 16565266163
6977 10197332029
7039 66388764919
7121 2172255090093293
7297 67176079843
7321 39426703747
7451 2216806619
7547 9871174121
7591 11426975213
7643 1065006193
7703 4947821773
7753 70917621361
7841 1799141929603
7853 2336314619
7963 1174080647
8087 3632551009
8209 1817653199 111550935323
8291 97956556547
8297 1768876625029
8461 61478319803
8521 3149157097
8573 1380973133
8609 2949977159
8821 31172337839
8837 2261989217
8863 7839607117
9029 2880449639
9049 29632126871
9151 20583216187
9209 2070279047273
9421 19380655097
9539 7713884053
9749 17927124133
9787 18504359197
9857 3338270191
9883 41723911039
9907 67896831941
"""


def verify(scanner):
    records = [list(map(int, line.split())) for line in DATA.splitlines() if line.strip()]
    assert len({row[0] for row in records}) == len(records) == 116
    highest_length = max(row[0] for row in records)
    output = run([scanner, str(D), '23', str(highest_length), '23'],
                 check=True, capture_output=True, text=True).stdout
    small = {}
    for line in output.splitlines():
        p, n, *qs = map(int, line.split())
        assert p == 23
        small[n] = qs

    reasons = defaultdict(list)
    for n, *qs in records:
        assert fmpz(n).is_prime() and qs == sorted(set(qs))
        assert all(q > D and fmpz(q).is_prime() and pow(23, n, 22*q) == 1 for q in qs)
        if any(q % 3 == 1 for q in qs):
            reasons['forbidden residue'].append(n)
            continue
        assert n in small
        remainder = (gmpy2.mpz(23)**n - 1) // 22
        for q in [*small[n], *qs]:
            assert remainder % q == 0
            while remainder % q == 0:
                remainder //= q
        if remainder == 1:
            reasons['open'].append(n)
        elif len(qs) >= 2:
            reasons['two named primes and another factor'].append(n)
        elif remainder % 3 == 1 and not gmpy2.is_square(remainder):
            # A single remaining allowed prime is 2 mod 3. Its power either
            # has residue 2 or is square.
            reasons['nonsquare remainder congruent to one modulo three'].append(n)
        elif not gmpy2.is_power(remainder) and gmpy2.powmod(2, remainder-1, remainder) != 1:
            reasons['composite non-power remainder'].append(n)
        else:
            reasons['open'].append(n)
    for reason, choices in sorted(reasons.items()):
        print(f'{reason}: {len(choices)} lengths {choices}', flush=True)
    return {n for reason, indices in reasons.items() if reason != 'open' for n in indices}


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    with TemporaryDirectory() as tmp:
        scanner = compile_tool(Path(tmp), 'five_thirds_component_factors')
        result = verify(scanner)
    assert len(result) == 116
    print(f'{len(result)} candidate lengths are excluded by the Crombie factors.', flush=True)


if __name__ == '__main__':
    main()
