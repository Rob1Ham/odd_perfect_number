"""Exact arithmetic for the number of residual primes when 61 has exponent four.

Run with ordinary Python. The accompanying research note proves the interval
bounds, the valuation cap and the joint-supplier criterion used at the leaves.
"""

from fractions import Fraction
from functools import cache
from math import ceil, floor, prod

from five_thirds_arithmetic import abundancy, prime_by_trial_division, sigma_power


R = 21491
FORCED = (131, R)
TARGET = Fraction(13 * 61**3, 131 * R)
CUTOFF = 7_000_000_000_000


def limiting_index(p):
    return Fraction(p, p - 1)


def check_component_restrictions():
    assert all(prime_by_trial_division(p) for p in (*FORCED, 13, 61))
    # Every further prime is at least 29 by monotonicity and the support mod 3.
    assert abundancy(23, 1) * abundancy(131, 1) > TARGET
    # If 3 divides the length at p, p²+p+1 divides 13*61³ in full.
    # Larger p cannot pass this divisibility test.
    numerator = 13 * 61**3
    assert 1718**2 + 1718 + 1 > numerator
    assert all(numerator % (p*p + p + 1) for p in range(29, 1718, 3))

    # A short component at 21491 introduces a forbidden divisor of sigma(t).
    forbidden = {3: 421, 5: 5, 7: 1009, 11: 23, 13: 8581,
                 17: 380461, 19: 196879, 23: 3313}
    for length, q in forbidden.items():
        assert prime_by_trial_division(q) and sigma_power(R, length - 1) % q == 0
        assert q in (5, 23) or (q % 3 == 1 and q not in (13, 61))
    assert all(any(length % ell == 0 for ell in (2, *forbidden))
               for length in range(2, 29))
    # At 131 only the lower bound 10 is needed, so check lengths 5 and 7.
    assert sigma_power(131, 4) % 5 == 0
    assert sigma_power(131, 6) % 127 == 0 and prime_by_trial_division(127)
    output = sigma_power(83, 4)
    assert output == 48_037_081 and output % 3 == 1 and prime_by_trial_division(output)


def check_small_largest_prime():
    h = (R - 1) // 2
    modulus = R**4
    roots = {pow(a, R**3, modulus) for a in range(1, R) if pow(a, h, R) == 1}
    assert len(roots) == h and all(pow(x, h, modulus) == 1 for x in roots)
    assert 1 in roots and min(roots - {1}) == 7_499_971_630_159
    assert CUTOFF < min(roots - {1}) and CUTOFF < R**3
    assert pow(131, h, R) == R - 1
    # Up to eight total primes: at most six other than 131 and R.
    # With no contributing length divisible by R², each weight is at most 4.
    # Otherwise two distinct 1 mod R targets have weights at most 2 apiece.
    assert max(6 * 4, 2 * 2 + 4 * 5) < 28 - 1


@cache
def component_intervals(p):
    """Point intervals for small exponents and one interval for the whole tail."""
    intervals = []
    e = 4
    while p**(e + 1) < 10**19:
        supplies_five = p % 5 == 1 and (e + 1) % 5 == 0
        if not supplies_five and (p, e) != (83, 4):
            value = abundancy(p, e)
            intervals.append((value, value))
        e += 2 if e % 6 == 4 else 4
    intervals.append((abundancy(p, e), limiting_index(p)))
    return tuple(intervals)


@cache
def is_prime(p):
    return prime_by_trial_division(p)


def interval_survivors(free_slots, minimum=29, *, cutoff=CUTOFF):
    """Exhaust the free slots with the reserved index between 1 and H(cutoff)."""
    survivors = set()

    def visit(slots, prefix, lower, upper):
        if lower >= TARGET:
            return
        if slots == 0:
            if upper > TARGET:
                survivors.add(prefix)
            return
        # If this fails, the current intervals do not give a finite cutoff.
        # Stop with an error, since omitting this branch would be unsound.
        assert upper < TARGET, prefix
        previous = prefix[-1] if prefix else minimum - 1
        start = max(previous + 1, floor(lower / (TARGET - lower)) + 1)
        p = start + (5 - start) % 6
        # For one slot, solve upper * p/(p-1) > TARGET exactly.
        end = ceil(TARGET / (TARGET - upper)) - 1 if slots == 1 else None
        while (p <= end if end is not None else
               upper * limiting_index(p)**slots > TARGET):
            if p not in FORCED and is_prime(p):
                for low_factor, high_factor in component_intervals(p):
                    visit(slots - 1, (*prefix, p),
                          lower * low_factor, upper * high_factor)
            p += 6

    lower = abundancy(131, 10) * abundancy(R, 28)
    upper = prod(limiting_index(p) for p in (*FORCED, cutoff))
    visit(free_slots, (), lower, upper)
    return survivors


def check_last_support(free_primes):
    known = (*FORCED, *free_primes)
    # A 13-supplier must have residue 1 mod 13. At 131 that would force 79.
    assert [p for p in known if p % 13 == 1] == [131]
    assert sigma_power(131, 12) % 79 == 0 and prime_by_trial_division(79)
    # A 61-supplier has order 1 or 5. The only possible known base has
    # order 5 and would also supply an extra 5.
    assert [p for p in known if pow(p, 5, 61) == 1] == [131]
    assert 131 % 61 != 1 and 131 % 5 == 1
    # Therefore the reserved largest prime supplies both. The joint-supplier
    # theorem requires two distinct *other* prime divisors equal to 1 mod 13.
    assert sum(p % 13 == 1 for p in known) < 2


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    check_component_restrictions()
    check_small_largest_prime()
    print("Verified the valuation obstruction for at most eight primes and P <= 7*10^12.")
    for slots in range(5):
        survivors = interval_survivors(slots)
        print(f"{slots} free primes besides 131, 21491 and P: {sorted(survivors)}")
        expected = {(29, 251, 5231, 5792789)} if slots == 4 else set()
        assert survivors == expected
        for support in survivors:
            check_last_support(support)
    print("Verified the exclusion of every support with at most seven residual primes.")
    assert not interval_survivors(5, minimum=59)
    print("With exactly eight residual primes, the least is 29, 41, 47 or 53.")
