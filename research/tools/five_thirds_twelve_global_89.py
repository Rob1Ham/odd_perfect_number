"""Exclude 89 as the least cofactor prime other than 61.

Assume 61*sigma(v)=65*v, at most nine prime divisors of v, and only 61
congruent to one modulo three. All component exponents are at least four.
The index bounds exclude three primes above 10^8. Divisor-sum components
force at least three for every remaining choice of the second ordinary prime.

Run with ordinary Python, python-flint, and a C++17 compiler.
"""
from math import prod

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, character_rows, independent_selections
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_mid_companions import component_factors
from five_thirds_twelve_pairs import TARGET, index, limit


CUTOFF = 10**8
FIXED = (61, 89)


def index_bounds():
    primes = [p for p in range(95, 200, 6) if fmpz(p).is_prime()]
    fixed_upper = prod(limit(p) for p in FIXED)

    # After reserving three large primes, the four least possible other
    # bases give the maximal limiting product. Their actual minimum index
    # already overshoots. Any other selection, including a shorter one,
    # is bounded by the next-best quartet.
    quartet = primes[:4]
    runner_up = [*quartet[:3], primes[4]]
    assert quartet == [101, 107, 113, 131] and runner_up[-1] == 137
    assert prod(index(p) for p in (*FIXED, *quartet)) > TARGET
    assert fixed_upper * prod(limit(p) for p in runner_up) * limit(CUTOFF)**3 < TARGET

    # With two large primes there are at most five other places. If the
    # second ordinary prime is >=131, even the five smallest give too little.
    seconds = primes[:3]
    assert seconds == [101, 107, 113] and primes[3] == 131
    upper = fixed_upper * limit(CUTOFF)**2
    assert upper * prod(limit(p) for p in primes[3:8]) < TARGET
    # This limiting argument by itself admits all three earlier starting primes.
    assert all(upper * prod(limit(p) for p in primes[i:i+5]) >= TARGET for i in range(3))
    return seconds


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    seconds = index_bounds()

    # For t<=9 actual primes, keep up to 8 small openings when at most one
    # is large. At least t-1 are retained, giving at most 10 doublings.
    # With exactly two large primes the second ordinary base x is known.
    # Retain 61,89,x and up to four further small primes, at least t-2
    # openings, giving at most 11 doublings even when there are fewer than 9.
    first_height = fmpz(1170 * prod(FIXED) * CUTOFF**6)**1024
    second_height = fmpz(1170 * prod(FIXED) * max(seconds) * CUTOFF**4)**2048
    sources = {*FIXED, *seconds, 21491}
    factors = component_factors(sources, max(first_height, second_height), 89)
    characters = character_moduli(prime_flags(1000), count=128)
    assert (61**5-1)//60 == 5*131*21491 and all(fmpz(p).is_prime() for p in (131, 21491))

    for second in [None, *seconds]:
        fixed = FIXED if second is None else (*FIXED, second)
        groups = {}
        for p in (*fixed, 21491):
            # The shared scanner has already removed 47 and selects an index
            # 5 modulo 6 at 61. It also permits 41, which is below 89.
            components = ((n, qs) for n, qs in factors[p] if 41 not in qs)
            rows, smooth = character_rows(p, components, fixed, 89, 9-len(fixed), characters)
            assert rows
            assert smooth == ([(5, (131, 21491))] if p == 61 else []), (second, p, smooth)
            groups[p] = set(rows)
        for source in (61, 21491):
            if second is None:
                # Nonzero distinct character vectors cannot be supported on one prime.
                assert groups[89].isdisjoint(groups[source])
            else:
                independent_selections(groups[89], groups[second], groups[source], [])
        if second is None:
            print('The components at 89 and 61 or its replacement force two primes above 10^8.',
                  flush=True)
        else:
            print(f'Second prime {second}: three independent sources force three primes above 10^8.',
                  flush=True)
    print('The index excludes three large primes. The least ordinary prime cannot be 89.',
          flush=True)


if __name__ == '__main__':
    verify()
