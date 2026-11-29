"""Independent exact replay for least ordinary cofactor primes 83 and 89.

Assume 61*sigma(v)=65*v, at most nine distinct prime divisors of v, and
61 its only prime one modulo three. The established cofactor exponent
and height theorems are used as in FiveThirdsMordell, FiveThirdsCofactor
and FiveThirdsTwelveFixedHeight. This executable uses the Python standard
library. Both its factor cutoff and its large-prime threshold are 100,000.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd, isqrt, prod


CUTOFF = 100_000
TARGET = Fraction(65, 61)
SECONDS = {83: (89, 101, 107, 113), 89: (101, 107, 113)}


@lru_cache(maxsize=None)
def limit(p):
    return Fraction(p, p - 1)


@lru_cache(maxsize=None)
def fourth(p):
    return Fraction(p**5 - 1, p**4 * (p - 1))


def prime_flags(maximum):
    flags = bytearray(b'\x01') * (maximum + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(maximum) + 1):
        if flags[p]:
            flags[p*p::p] = bytes(1 + (maximum-p*p)//p)
    return flags


def index_bounds(flags):
    # Reserve any three primes above D. Among the at most five remaining
    # primes besides 61, retain precisely the set S below 239. Missing
    # positions each have limiting index no greater than H(239).
    candidates = [q for q in range(83, 239, 6) if flags[q]]
    upper = Fraction(0)
    worst = None
    rows = 0
    for size in range(6):
        for subset in combinations(candidates, size):
            if fourth(61) * prod(map(fourth, subset)) > TARGET:
                continue
            rows += 1
            bound = limit(61) * prod(map(limit, subset)) * limit(239)**(5-size)
            if bound > upper:
                upper, worst = bound, subset
    assert rows == 4_908 and worst == (83, 89, 101, 107)
    assert upper == Fraction(1_163_860_653_911, 1_092_271_488_000)
    assert upper * limit(99_212)**3 < TARGET <= upper * limit(99_211)**3
    assert upper * limit(CUTOFF)**3 < TARGET
    print(f'Uniformly at most two primes exceed {CUTOFF} if the least ordinary prime is at least 83.')

    for z, expected in SECONDS.items():
        # With exactly two large primes the limiting product with only 61
        # and z as small bases is too low. Starting at the next small base
        # w, the five smallest allowable primes maximize the remaining index.
        prefix = limit(61) * limit(z) * limit(CUTOFF)**2
        assert prefix < TARGET
        next_primes = [q for q in range(z+6, 300, 6) if flags[q]]
        possible = []
        for i, w in enumerate(next_primes):
            window = next_primes[i:i+5]
            assert len(window) == 5
            if prefix * prod(map(limit, window)) < TARGET:
                break  # Every larger w gives a smaller limit, even beyond 300.
            possible.append(w)
        else:
            raise AssertionError('Increase the range for the second-base bound.')
        assert tuple(possible) == expected


def length_caps():
    # For t<=9 and <=1 large prime retain at least t-1 openings, including
    # 61,z and at most six more (cap the retained set at eight). For exactly
    # two large retain all t-2 small openings, including 61,z,w. Thus the
    # height exponents are bounded by 2^10 and 2^11, respectively. The
    # component size inequality gives 18*p^(2e) <= 1170*v.
    height = max((1170*61*89*CUTOFF**6)**1024, (1170*61*89*113*CUTOFF**4)**2048)
    bases = sorted({61, 21491, *SECONDS, *(w for ws in SECONDS.values() for w in ws)})
    caps = {}
    for p in bases:
        low = 0
        high = height.bit_length() // (2*(p.bit_length()-1)) + 1
        while high-low > 1:
            trial = (low+high)//2
            if 18*p**(2*trial) > height:
                high = trial
            else:
                low = trial
        assert 18*p**(2*(high-1)) <= height < 18*p**(2*high)
        caps[p] = high
    assert caps == {61: 16551, 83: 15397, 89: 15158, 101: 14743,
                    107: 14561, 113: 14392, 21491: 6821}
    return caps


def allowed(q):
    # The least eligible z across both branches is 83. The exceptions 5
    # and 13 divide 65. Keeping all rows allowed by 83 enlarges the 89 case.
    return q in (5, 13, 61) or (q >= 83 and q % 3 == 2)


def small_outputs(p, ell, flags):
    # A divisor q of Phi_ell(p) with q | p-1 must equal ell; otherwise
    # the multiplicative order is ell and the odd prime satisfies
    # q = 1 mod 2*ell. All reported factors have their valuations stripped.
    primes = [ell] if (p-1) % ell == 0 else []
    if any(not allowed(q) for q in primes):
        return None
    for q in range(2*ell+1, CUTOFF+1, 2*ell):
        if flags[q] and (p-1) % q and pow(p, ell, q) == 1:
            if not allowed(q):
                return None
            primes.append(q)
    return primes


def removed_product(p, ell, outputs):
    result = 1
    for q in outputs:
        power = q
        assert pow(p, ell, (p-1)*power) == 1
        while pow(p, ell, (p-1)*power*q) == 1:
            power *= q
        result *= power
    return result


def signatures(p, cap, flags, moduli):
    modulus = prod(moduli)
    vectors = set()
    smooth = []
    for ell in range(5, cap+1, 2):
        if not flags[ell] or (p == 61 and ell % 6 != 5):
            continue
        outputs = small_outputs(p, ell, flags)
        if outputs is None:
            continue
        removed = removed_product(p, ell, outputs)
        divisor = (p-1)*removed
        # The full power is needed only if its leading term could fit in
        # `removed`; ordinarily one modular exponentiation gives all bits.
        if ell-1 < removed.bit_length() and p**ell == divisor+1:
            smooth.append((ell, tuple(outputs)))
            continue
        value, remainder = divmod(pow(p, ell, divisor*modulus)-1, divisor)
        assert remainder == 0 and gcd(value, modulus) == 1
        # Euler's criterion gives -1 on nonsquares. Every column uses an
        # odd prime strictly below the cutoff, so all entries are nonzero.
        bits = 0
        for i, q in enumerate(moduli):
            symbol = pow(value % q, (q-1)//2, q)
            assert symbol in (1, q-1)
            if symbol == q-1:
                bits |= 1 << i
        assert bits, (p, ell)
        vectors.add(bits)
    assert vectors
    assert smooth == ([(5, (5, 131, 21491))] if p == 61 else []), (p, smooth)
    return vectors


def independent(*groups):
    # One vector is chosen per source. Single, pair and triple dependence
    # are all checked, irrespective of common divisors of the residuals.
    assert 2 <= len(groups) <= 3 and all(groups)
    if any(0 in group for group in groups) or any(a & b for a, b in combinations(groups, 2)):
        return False
    if len(groups) == 2:
        return True
    first, second, third = sorted(groups, key=len)
    return all((a ^ b) not in third for a in first for b in second)


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert independent({1}, {2}, {4}) and not independent({1}, {2}, {3})
    assert not independent({0}, {2}) and not independent({2}, {2})
    flags = prime_flags(CUTOFF)
    index_bounds(flags)
    caps = length_caps()
    moduli = [q for q in range(1009, 2200) if flags[q]][:80]
    assert len(moduli) == 80
    groups = {p: signatures(p, cap, flags, moduli) for p, cap in caps.items()}
    assert (61**5-1)//60 == 5*131*21491 and flags[131] and flags[21491]
    for z, seconds in SECONDS.items():
        for source in (61, 21491):
            assert source not in (z, *seconds)
            assert independent(groups[z], groups[source])  # forces at least two large primes
            for w in seconds:
                assert w != z and independent(groups[z], groups[w], groups[source])
        print(f'Least ordinary prime {z} excluded; possible second bases {seconds} all fail.')
    print(f'Verified {len(moduli)} character columns, from {moduli[0]} through {moduli[-1]}.')
    return {p: len(rows) for p, rows in groups.items()}


if __name__ == '__main__':
    print('Distinct nonzero vectors by base:', verify())
