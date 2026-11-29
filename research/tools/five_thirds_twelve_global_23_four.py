"""Four primes above 10^8 when the least ordinary cofactor prime is 23.

Enumerate all possible further small primes on this branch. Apply five-source
character tests to the upper range of the next ordinary base after 23.
Requires python-flint and a C++17 compiler.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from functools import cache
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_global_29 import verify_four
from five_thirds_twelve_global_47_53 import compile_tool
from five_thirds_twelve_pairs import TARGET, index, limit, component_cap
from five_thirds_twelve_remaining_companions import scan

D = 10**8
H = cache(limit)
LOW = index(23,30)*index(61,106)
HIGH = H(23)*H(61)*H(D)**4


def support_intervals(primes, *, upper=HIGH):
    """Return (x,y,first,last) with a half-open range of indices for z.

    In a twelve-prime witness there are exactly three additional small
    bases besides 23,61. For at most eleven primes use the prior complete
    cofactor exclusion. For the upper range tested here we also check all
    shorter prefixes directly, allowing any support of size at most twelve.
    """
    intervals = []
    shorter = []
    assert upper < TARGET
    for i, x in enumerate(primes):
        if upper*H(x)**3 <= TARGET:
            break
        lx, hx = LOW*index(x), upper*H(x)
        if lx >= TARGET:
            continue
        assert hx < TARGET
        end = int(2*TARGET/(TARGET-hx))
        for y in primes[i+1:bisect_right(primes, end)]:
            ly, hy = lx*index(y), hx*H(y)
            if ly >= TARGET:
                continue
            if TARGET <= hy:
                shorter.append((x,y))
            minimum = max(y+1, int(ly/(TARGET-ly))+1)
            maximum = min(D,int(TARGET/(TARGET-hy))) if hy < TARGET else D
            a, b = bisect_left(primes,minimum), bisect_right(primes,maximum)
            while a < b and ly*index(primes[a]) >= TARGET:
                a += 1
            while a < b and hy*H(primes[b-1]) <= TARGET:
                b -= 1
            if a < b:
                intervals.append((x,y,a,b))
    return intervals, shorter


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    flags = prime_flags(D)
    # The fixed components' fourth powers exclude every other base through
    # 395. All ordinary cofactor primes are 5 modulo 6, so the next is >=401.
    assert index(61)*index(23)*index(395) > TARGET
    primes = [q for q in range(401,D,6) if flags[q]]
    intervals, shorter = support_intervals(primes)
    counts = Counter()
    for x, _, first, last in intervals:
        counts[x] += last-first
    assert len(intervals) == 2274 and sum(counts.values()) == 6187250
    # Prior eleven-prime exclusion leaves full support here. Five small
    # opening labels leave at most 13 doublings. The component-square
    # estimate then bounds the actual exponent length at each fixed base.
    largest = max((x*y*primes[j-1], (x,y,primes[j-1])) for x,y,_,j in intervals)
    assert largest == (1131982775481881, (401,28229,99999989))
    global_height = fmpz(1170*23*61*largest[0])**8192
    assert (component_cap(global_height,23),component_cap(global_height,61)) == (63976,48797)
    print('With four large primes on full twelve-prime support, the lengths at 23 '
          'and 61 are at most 63976 and 48797, respectively.', flush=True)
    threshold = 797
    assert all(x < threshold for x, _ in shorter)
    tuples = [(x,y,z) for x,y,a,b in intervals if x>=threshold for z in primes[a:b]]
    print(f'{len(intervals)} nonempty two-base intervals cover {sum(counts.values())} '
          f'triples; {len(tuples)} triples have next base at least {threshold}.', flush=True)
    assert len(tuples) == 11
    # Opening all five small bases leaves at most 13 doublings. Every
    # actual small divisor is one of these five or a divisor of 65, hence
    # a sieve that covers the largest listed small base suffices here.
    height = fmpz(1170*23*61*max(map(prod, tuples)))**8192
    bases = {23,61,*set().union(*tuples)}
    screen = max(max(bases), max(component_cap(height,p) for p in bases)+1)
    chars = character_moduli(flags, count=128)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        scanner = compile_tool(work, 'five_thirds_component_factors')
        checker = compile_tool(work, 'five_thirds_five_character_pairs')
        raw = scan(scanner, bases, screen, height, chars, minimum=23, excluded=())
        rows = {p: [(n, small, word) for n, small, word in group
                    if all(q in (5,13,23,61) or q >= 401 for q in small)]
                for p, group in raw.items()}
        verify_four(checker, work, tuples, rows, least=23)
    print(f'With four large primes the next ordinary base after 23 is below {threshold}.')


if __name__ == '__main__':
    verify()
