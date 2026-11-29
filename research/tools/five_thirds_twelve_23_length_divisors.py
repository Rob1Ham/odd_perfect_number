"""Prime divisors through 387 of the exponent length at 23.

The forbidden-factor table applies at every support size in the two-residue
family. Its data are from the public Ochem--Rao factor list, with entries also
given in the Brent--Montgomery--te Riele extended Cunningham tables. Every
prime and every divisibility claim below is checked from its literal values.
The four-large-prime branch admits additional quotient-character and exact
support tests, using at most nine cofactor primes and the cutoff 10^8.

Sources:
https://www.lirmm.fr/~ochem/opn/
https://arxiv.org/abs/1004.3169
"""
from bisect import bisect_left
from math import gcd, prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_23_four import support_intervals
from five_thirds_twelve_global_29 import verify_four
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_pairs import component_cap
from five_thirds_twelve_rank_five import quadratic_signature
from five_thirds_twelve_remaining_companions import scan

D = 10**8
FIXED = {5, 13, 23, 61}
FORBIDDEN = {
    41: 83,
    43: 173,
    47: 1612759,
    53: 107,
    59: 451573729,
    61: 4217468380980037880092527701441161,
    67: 269,
    71: 2131,
    73: 632911,
    79: 317,
    83: 27736074503263071062950778805992164759,
    89: 66751,
    97: 37831,
    101: 60995271744164064381251354574233758233622988684863,
    107: 5106469,
    109: 70924339,
    113: 227,
    127: 7621,
    131: 263,
    139: 3532723165886359,
    149: 94673909021845160503,
    151: 907,
    157: 142312430685739336109926069821619,
    163: 1395279662546069925421,
    167: 647293,
    173: 54936055235531350029500875239872637241592641572622998887685832350605768590140610644829027836662159731301206226596278418430249918711923509242541669564868878437334834746381680758981106543,
    179: 359,
    181: 1823259337,
    191: 383,
    193: 31267,
    197: 2552039898438897782997533899231,
    199: 147062618061650787697186553339612074897760491,
    211: 2430827736884899121251134526774651064751079897,
    223: 2677,
    227: 92028788094294615772707089446163452893712194601507,
    229: 1189559737,
    239: 84971271349,
    241: 1447,
    251: 136658040094507,
    257: 170828237554217077107423405553,
    269: 3229,
    271: 34147,
    277: 4987,
    281: 5059,
    283: 1699,
    307: 1954228039577198139017863240041341137,
    311: 44064912776133885127,
    313: 324859980031,
    317: 8437049938324248673865317,
    337: 515611,
    347: 25015231,
    349: 1020154973659064101,
    353: 9576757928581,
    359: 23050321866642062442105078785832145993,
    367: 2257051,
    373: 2884341857893297,
    383: 16087,
}

LARGE_PAIRS = {
    103: (6140794155332669818199, 1340663819668652196151778627618820919162438479039584195854984163373080111285603355812898815448531485387561410432828847),
    233: (24137272445670323, 34869874522562746287850787),
    331: (22660612322651267, 61419747132577516945116588509),
}

REQUIRED_SMALL = {137: 47129, 263: 2773073, 293: 127163, 331: 15786053, 379: 7023629}


def certify_factor(n, q):
    assert fmpz(n).is_prime() and fmpz(q).is_prime()
    assert (pow(23, n, 22*q)-1) % (22*q) == 0 and gcd(q, 65) == 1


def direct_table():
    for n, q in FORBIDDEN.items():
        certify_factor(n, q)
        assert q not in (23, 61) and (q < 401 or q % 3 == 1)
    survivors = set(LARGE_PAIRS) | set(REQUIRED_SMALL)
    primes = {n for n in range(41, 388) if fmpz(n).is_prime()}
    assert set(FORBIDDEN) == primes - survivors and len(FORBIDDEN) == 57
    for n, q in REQUIRED_SMALL.items():
        certify_factor(n, q)
        assert 401 <= q <= D and q % 6 == 5
    print(f'{len(FORBIDDEN)} prime indices through 387 forbidden at arbitrary support. '
          f'Special cases {sorted(survivors)}.', flush=True)


def fixed_small_supports():
    flags = prime_flags(D)
    primes = [p for p in range(401,D,6) if flags[p]]
    intervals, shorter = support_intervals(primes)
    # Exactly four large primes leave at most three small bases beyond 23,61.
    # The other possibilities (no, one or two such bases) are checked by
    # support_intervals: each proper feasible pair is in 'shorter'.
    max_product = max(max((x*y*primes[b-1] for x,y,_,b in intervals)),
                      max(map(prod, shorter), default=1))
    height = fmpz(1170*23*61*max_product)**8192
    groups = {}
    for n, q in REQUIRED_SMALL.items():
        k = bisect_left(primes, q)
        assert primes[k] == q and all(q not in row for row in shorter)
        rows = []
        for x,y,a,b in intervals:
            if q in (x,y):
                rows.extend((x,y,p) for p in primes[a:b])
            elif a <= k < b:
                rows.append((x,y,q))
        groups[n] = rows
    assert {n:len(rows) for n,rows in groups.items()} == {137:8,263:5,293:3,331:1,379:2}
    return height, groups


def four_large_quotients(scanner, chars, height, pairs=LARGE_PAIRS):
    """Project away the square classes of two named large prime divisors."""
    for n, (a, b) in pairs.items():
        assert a != b
        for q in (a, b):
            certify_factor(n, q)
            assert q > D and q % 6 == 5
    bases = {61, *(q for pair in pairs.values() for q in pair)}
    raw = scan(scanner, bases, D, height, chars, minimum=23, excluded=(41,47))
    for n, (a, b) in pairs.items():
        wa, wb = (quadratic_signature(q, chars) for q in (a,b))
        first, second = sorted((wa, wb), reverse=True)
        second = min(second, second ^ first)
        assert second and first.bit_length() != second.bit_length()
        pivots = (first, second)

        def project(word):
            # Clearing each pivot bit is linear over F2. The kernel is
            # exactly the span of the two forced large-prime signatures.
            for pivot in pivots:
                word = min(word, word^pivot)
            return word

        assert all(project(t) == 0 for t in (wa,wb,wa^wb))
        groups = []
        for p in (61,a,b):
            # Each actual prime output through D is special or >=401;
            # all ordinary large primes give actual square classes in the
            # domain. Zero and equal cosets would be unusable and fail here.
            rows = [v for _, small, v in raw[p]
                    if all(q in FIXED or (q >= 401 and q % 6 == 5) for q in small)]
            group = {project(v) for v in rows}
            assert group and 0 not in group, (n,p,'zero quotient')
            groups.append(group)
        independent_selections(*groups, [])
        print(f'Index {n}: two fixed large primes and three independent quotient classes.', flush=True)


def exclude_finite_supports(scanner, checker, work, chars, groups):
    bases = {23,61,*(p for rows in groups.values() for row in rows for p in row)}
    height = fmpz(1170*23*61*max(prod(row) for rows in groups.values() for row in rows))**8192
    # All true small factors of these full supports lie below screen.
    screen = max(bases)
    raw = scan(scanner, bases, screen, height, chars, minimum=23, excluded=(41,47))
    for n, possible in groups.items():
        # n divides the actual length at 23. Choosing this particular prime
        # divisor, even if the length has other divisors, supplies a valid row.
        rows = {p: [(ell, small, word) for ell, small, word in components
                    if (p != 23 or ell == n) and all(q in FIXED or q>=401 for q in small)]
                for p, components in raw.items()}
        assert len(rows[23]) == 1 and rows[23][0][2]
        verify_four(checker, work, possible, rows, least=23)
        print(f'Index {n}: required prime {REQUIRED_SMALL[n]} excludes {len(possible)} supports.', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    direct_table()
    height, groups = fixed_small_supports()
    chars = character_moduli(prime_flags(1000), count=128)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner = compile_tool(work, 'five_thirds_component_factors')
        checker = compile_tool(work, 'five_thirds_five_character_pairs')
        four_large_quotients(scanner, chars, height)
        exclude_finite_supports(scanner, checker, work, chars, groups)
    cap = component_cap(height, 23)
    assert cap < 389**2
    print(f'With the established exclusions at 31 and 37, all prime divisors of the '
          f'length at 23 are at least 389. On this four-large branch the length is '
          f'at most {cap}, so it is prime.')


if __name__ == '__main__':
    main()
