"""Check which of the 394 fourth primes could supply 13 or 61 in the recurring prefix."""

from fractions import Fraction
from math import ceil, prod

from five_thirds_hundred_billion import (
    Y_UPPER, correction, exclude_mixed_block, fixed_floors, no_power_pair, scaled_error,
)
from five_thirds_quarter_trillion import TRIAL_PRIMES, trial_divisors
from five_thirds_rational_gap import (
    FORCED, LARGEST_INDEX_BOUND, R, TARGET, is_prime, limiting_index, sigma_power,
)
from five_thirds_twenty_five_billion import BILLION, check_fourth_prime_window


PREFIX = (29, 251, 5231)
X_MIN, X_END = 5 * BILLION, 25 * BILLION
EXTRA_DIVISORS = (4094809, 11672839, 115834487, 118061597)


def required_length_prime(base, target):
    # The length is odd and coprime to 3. The only eligible orders are 1
    # at 13 and 1 or 5 at 61. Order 1 requires the target to divide the length.
    if base % target == 1:
        return target
    if target == 61 and pow(base, 5, 61) == 1 and base % 5 != 1:
        return 5
    return None


def exclude_odd_multiplicity(u, ratio, floors):
    block = sigma_power(u, 12)
    rest, remainder = divmod(block, 13 * 131)
    assert remainder == 0
    assert all(rest % q for q in (13, 61, *floors))
    assert rest % 3 == 2 and Y_UPPER < rest < min(10**151, X_MIN**9)
    low = correction(floors) * (1 - Fraction(1, X_MIN**5))**2 / ratio
    high = LARGEST_INDEX_BOUND / ratio
    for count, modulus in ((3, 7), (5, 31), (7, 29)):
        # Any pure power of either prime is also a power modulo this modulus.
        assert rest % modulus not in {pow(a, count, modulus) for a in range(modulus)}
        for x_power in range(1, count):
            assert no_power_pair(rest, x_power, count - x_power, X_MIN, X_END - 1, low, high)


def possible_suppliers(primes, target):
    eligible = 0
    remaining = []
    for u in primes:
        length_prime = required_length_prime(u, target)
        if length_prime is None:
            continue
        eligible += 1
        fixed = (*FORCED, *PREFIX, u)
        block = sigma_power(u, length_prime - 1)
        outputs = (13, 61, *fixed)
        witnesses = (*trial_divisors(block), *(q for q in EXTRA_DIVISORS if block % q == 0))
        if any(q not in outputs and (q < X_MIN or q % 3 == 1) for q in witnesses):
            continue
        floors = {131: 36, R: 52, 29: 10, 251: 6, 5231: 6, u: length_prime - 1}
        ratio = TARGET / prod(limiting_index(p) for p in fixed)
        if exclude_mixed_block(u, length_prime, floors, ratio, X_MIN, X_END - 1):
            continue
        if target == 13 and u == 5803253:
            exclude_odd_multiplicity(u, ratio, floors)
            continue
        remaining.append(u)
    return eligible, remaining


def check_prefix_suppliers():
    primes = check_fourth_prime_window()
    # All witnesses used from the trial table or the four additional values are prime.
    assert all(is_prime(q) for q in (*TRIAL_PRIMES, *EXTRA_DIVISORS))
    fixed = (*FORCED, *PREFIX)
    assert [p for p in fixed if required_length_prime(p, 13)] == [131]
    assert is_prime(79) and sigma_power(131, 12) % 79 == 0 and 79 % 3 == 1
    assert all(required_length_prime(p, 61) is None for p in fixed)
    assert possible_suppliers(primes, 13) == (30, [])
    eligible, remaining = possible_suppliers(primes, 61)
    assert eligible == 23 and remaining == [5803907, 5804639]
    assert all(u % 61 == 1 for u in remaining)
    for u, expected_cap in zip(remaining, (7651154996, 6560517136), strict=True):
        prefix = (*PREFIX, u)
        ratio = TARGET / prod(limiting_index(p) for p in (*FORCED, *prefix))
        high = limiting_index(X_MIN) * LARGEST_INDEX_BOUND
        assert high < ratio
        cap = ceil(ratio / (ratio - high))
        assert cap == expected_cap
        # Both unknown primes are at most cap, since x < y.
        floors, _ = fixed_floors(prefix, ratio, X_MIN, cap, cap)
        assert [floors[p] for p in (*FORCED, *prefix)] == [36, 52, 44, 26, 18, 10]
        assert scaled_error(ratio, correction(floors), X_MIN) * cap**2 < 1
        print(f"At fourth prime {u} the cap {cap:,} on y excludes the entire list.")
    print("Exactly one of x, y, P supplies the single factor of 13.")
    print("The three required factors of 61 also come entirely from x, y, P.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the proof checks execute.")
    check_prefix_suppliers()
