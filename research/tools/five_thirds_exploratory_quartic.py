"""Exploratory exact replay for the recurring (29, 251, 5231) prefix.

Run from the repository root with `python3 research/tools/five_thirds_exploratory_quartic.py`.
The computation is conditional on the exact-61^4, nine-prime branch inputs:

* I(t) = 13*61^3/(131*21491). The support of t is exactly
  131, 21491, 29, 251, 5231, u, x, y, P, with 5231 < u < x < y < P.
* All nine primes are 5 mod 6. Their exponents are even and at least four,
  and none of the exponent lengths e+1 is divisible by three.
* The exponents at 131 and 21491 are at least 36 and 52, respectively.
* 5*10^9 <= x < 25*10^9, y < 2*10^31 and P > 10^151.

For the preceding branch restrictions see `five_thirds_nine_support.py` and
`five_thirds_hundred_billion.py`. This file
independently derives the window, the additional component floors and the
finite exclusions from them. Only the ordinary exact arithmetic helpers from
`five_thirds_arithmetic` are imported. There is no Lean integration.
"""

from bisect import bisect_left, bisect_right
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from math import ceil, floor, gcd, isqrt, prod

from five_thirds_arithmetic import prime_by_trial_division, sigma_power


FIXED = (131, 21491, 29, 251, 5231)
TARGET = Fraction(13 * 61**3, 131 * 21491)
X_MIN, X_END = 5 * 10**9, 25 * 10**9
Y_MAX, P_MIN = 2 * 10**31, 10**151
FIXED_FLOORS = (36, 52, 46, 28, 18)
WITNESSES = {
    29: {3: 67, 5: 732541, 7: 7, 11: 23, 13: 521, 17: 3911, 19: 1386659,
         23: 131327761273, 29: 59, 31: 36767, 37: 149, 41: 83, 43: 173},
    251: {3: 43, 5: 5, 7: None, 11: 309277, 13: None, 17: None, 19: 2281, 23: 47},
    5231: {3: 7, 5: 5, 7: 71, 11: 4643, 17: 103},
}
# For these three prime repunits the product of certified factors of n-1
# exceeds sqrt(n). Base 2 witnesses every factor in Pocklington's theorem.
CERTIFICATES = {
    7: (1609, 1471, 251), 13: (11173, 9601, 1609, 1471),
    17: (1984563001, 349371313, 14517809),
}
is_prime = cache(prime_by_trial_division)


def limiting_index(p):
    return Fraction(p, p - 1)


J = limiting_index(P_MIN)


def correction(primes, exponents):
    assert len(primes) == len(exponents)
    return prod(1 - Fraction(1, p**(e + 1)) for p, e in zip(primes, exponents))


def quartic(x):
    return ((x + 1) * x + 1) * x**2 + x + 1


def window():
    assert all(is_prime(p) and p % 6 == 5 for p in FIXED)
    for p, ell, q in ((29, 5, 732541), (29, 7, 7), (251, 5, 5), (5231, 5, 5)):
        assert sigma_power(p, ell - 1) % q == 0 and is_prime(q)
        # 1 mod 3 outside 13,61, or smaller than every residual prime.
        assert q not in (13, 61) and (q % 3 == 1 or q < min(FIXED))
    ratio = TARGET / prod(map(limiting_index, FIXED))
    low = correction(FIXED, (36, 52, 10, 6, 6)) * (1 + Fraction(1, X_END))
    high = limiting_index(X_MIN)**2 * J
    assert max(low, high) < ratio
    first, last = floor(low / (ratio - low)) + 1, ceil(ratio / (ratio - high)) - 1
    assert (first, last) == (5794131, 5806242)
    return [u for u in range(first + (5 - first) % 6, last + 1, 6) if is_prime(u)]


def check_fixed_floors(candidates):
    possible_small = {13, 61, *FIXED, *candidates}
    for p, exponent in zip(FIXED[2:], FIXED_FLOORS[2:]):
        excluded = set()
        for ell, q in WITNESSES[p].items():
            block = sigma_power(p, ell - 1)
            if q is None:
                q = block
                factors = CERTIFICATES[ell]
                assert prod(factors)**2 > q and (q - 1) % prod(factors) == 0
                assert pow(2, q - 1, q) == 1
                assert all(is_prime(f) and gcd(pow(2, (q - 1) // f, q) - 1, q) == 1
                           for f in factors)
            else:
                assert is_prime(q) and block % q == 0
            assert is_prime(ell) and q not in possible_small and (q < X_MIN or q % 3 == 1)
            excluded.add(ell)
        if p == 5231:
            block = sigma_power(p, 12)
            q = 40165725956981  # The only possible free prime for this factor is y.
            assert is_prime(q) and X_END < q <= block < P_MIN and block % q == 0
            rest = block // q
            assert gcd(block, prod(possible_small)) == 1 and rest % q
            assert X_END < rest < X_MIN**5 and rest % 3 == 2
            assert rest % 7 not in {pow(a, 3, 7) for a in range(7)}
            excluded.add(13)  # rest would have to be x or x^3.
        assert all(any(length % ell == 0 for ell in excluded)
                   for length in range(3, exponent + 1, 2))


def bounds(ratio, g):
    # K > g I(x^4), also K < H(x) H(y) J. Both inversions are outward.
    start, end = X_MIN - 1, X_END
    assert g * quartic(end) < ratio * end**4
    while end - start > 1:
        mid = (start + end) // 2
        if g * quartic(mid) < ratio * mid**4:
            end = mid
        else:
            start = mid
    high = limiting_index(end) * J
    assert high < ratio
    y_max = min(Y_MAX, ceil(ratio / (ratio - high)))
    return end, min(X_END, y_max), y_max


def integer_root(n, k):
    if k == 1 or n < 2:
        return n
    if k == 2:
        return isqrt(n)
    r = 1 << ((n.bit_length() + k - 1) // k)
    while True:
        new = ((k - 1) * r + n // r**(k - 1)) // k
        if new >= r:
            return r
        r = new


def excludes_power_pair(n, i, j, limits, low, high):
    """Check n=x^i y^j against low H(x)H(y) <= 1 <= high H(x)H(y)."""
    x_min, x_max, y_max = limits
    todo = [(x_min, x_max)]
    while todo:
        left, right = todo.pop()
        lower_y = max(left + 1, integer_root((n - 1) // right**i, j) + 1)
        upper_y = min(y_max, integer_root(n // left**i, j))
        if lower_y > upper_y:
            continue
        if low.numerator * right * upper_y > low.denominator * (right - 1) * (upper_y - 1):
            continue
        if high.numerator * left * lower_y < high.denominator * (left - 1) * (lower_y - 1):
            continue
        if left == right:
            if left % 6 == 5 and n % left**i == 0:
                y = integer_root(n // left**i, j)
                if lower_y <= y <= upper_y and y % 6 == 5 and left**i * y**j == n:
                    return False
        else:
            mid = (left + right) // 2
            todo.extend(((left, mid), (mid + 1, right)))
    return True


def exclude_length(ell, primes, ratio, limits):
    x_min, x_max, y_max = limits
    n = sigma_power(primes[-1], ell - 1)
    small_support = 13 * 61 * prod(primes)
    while (factor := gcd(n, small_support)) > 1:
        n //= factor
    assert 1 < n < P_MIN  # All remaining factors must be x or y.
    for d in SMALL_PRIMES:
        if n % d == 0 and (d < x_min or d % 3 == 1):
            return True
    # The minimum component length under this hypothesis is ell, including
    # on rows where a smaller length has not yet been ruled out.
    g = correction(primes, (*FIXED_FLOORS, ell - 1))
    low = g * (1 - Fraction(1, x_min**5))**2 / ratio
    high = J / ratio
    total = 1
    while x_min**total <= n:
        if n <= y_max**total and n % 3 == pow(2, total, 3):
            root = integer_root(n, total)
            if root**total == n and x_min <= root <= y_max:
                return False  # Includes every possible pure power of x or y.
            for i in range(1, total):
                if not excludes_power_pair(n, i, total - i, limits, low, high):
                    return False
        total += 1
    return True


def small_primes(limit):
    sieve = bytearray(b'\x01') * (limit + 1)
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p::p] = bytes((limit - p * p) // p + 1)
    return [p for p, flag in enumerate(sieve) if flag]


SMALL_PRIMES = small_primes(150000)


def gap(ratio, g, limits, exponent):
    # Bxy-A(x-1)(y-1) is odd and 0 mod 3, hence has magnitude at least 3.
    x_min, x_max, y_max = limits
    a, b = ratio.as_integer_ratio()
    assert a % 2 == 0 and b % 2 == 1 and a % 3 == b % 3 != 0
    error = (x_max * y_max * ((1 - g) + (J - 1)) + Fraction(y_max, x_min**exponent)
             + Fraction(1, x_min**3))
    return b * limiting_index(x_min)**2 * error < 3


def smooth_products():
    # Every prime q dividing Phi_5(x), other than 5, has ord_q(x)=5 and q=1 mod 5.
    # The balance bounds v_61 by three. The total block is smaller than P.
    limit = quartic(X_END)
    assert limit < P_MIN
    assert [p for p in (13, 61, *FIXED) if p % 5 == 1] == [61, 131, 21491, 251, 5231]
    products = [1]
    for p in (61, 131, 251, 5231, 21491):
        updated = []
        for value in products:
            power = 0
            while value <= limit and (p != 61 or power <= 3):
                updated.append(value)
                value *= p
                power += 1
        products = updated
    return sorted(products)


def quartic_row(u, ratio, g, limits, products, totals):
    x_min, x_max, y_max = limits
    x_max = min(x_max, X_END - 1)
    first = x_min + (5 - x_min) % 6
    last = x_max - (x_max - 5) % 6
    assert first <= last
    low = g * (1 - Fraction(1, x_min**5)) / ratio
    high = J / ratio
    min_value, max_value = quartic(x_min), quartic(x_max)

    @lru_cache(maxsize=32768)
    def upper(x):
        value = quartic(x)
        numerator = high.denominator * x**4
        denominator = numerator - high.numerator * value
        assert denominator > 0  # high*I(x^4)<1 by the finite y ceiling.
        y = min(y_max, numerator // denominator)
        # y divides Phi_5(x), is 5 mod 6, and has order five as a target.
        return value, y - (y - 11) % 30

    def check_mixed(cofactor, k):
        # As x increases, Phi_5(x) increases and both y endpoint functions
        # decrease. Find the last grid point consistent with the upper endpoint.
        value, y = upper(first)
        if value > cofactor * y**k:
            return
        left, right = 0, (last - first) // 6 + 1
        while right - left > 1:
            mid = (left + right) // 2
            value, y = upper(first + 6 * mid)
            if value <= cofactor * y**k:
                left = mid
            else:
                right = mid
        x = first + 6 * left
        value, _ = upper(x)
        numerator = low.denominator * x**4
        denominator = numerator - low.numerator * value
        # Any crossing surviving both endpoint tests needs direct examination.
        if denominator > 0:
            y = -(-numerator // denominator)
            y += (11 - y) % 30
            assert value < cofactor * y**k, (u, x, cofactor, k)

    # Phi_5(x)<(x+1)^4<=y^4. Enumerate the possible powers of y and all
    # fixed-support cofactors. Since x,y are 2 mod 3, M must be (-1)^k mod 3.
    for k in range(4):
        smallest = -(-min_value // y_max**k)
        largest = max_value // (x_min + 1)**k
        factor = 1
        while factor <= largest:
            left = bisect_left(products, -(-smallest // factor))
            right = bisect_right(products, largest // factor)
            for base in products[left:right]:
                cofactor = base * factor
                if cofactor % 3 != pow(2, k, 3):
                    continue
                totals[k] += 1
                if k:
                    check_mixed(cofactor, k)
                else:
                    x = isqrt(isqrt(cofactor))
                    assert not (first <= x <= last and x % 6 == 5 and quartic(x) == cofactor)
            if u % 5 != 1:
                break
            factor *= u


def main():
    candidates = window()
    assert len(candidates) == 394
    check_fixed_floors(candidates)
    products = smooth_products()
    excluded = Counter()
    totals = Counter()
    for u in candidates:
        primes = (*FIXED, u)
        ratio = TARGET / prod(map(limiting_index, primes))
        g = correction(primes, (*FIXED_FLOORS, 4))
        limits = bounds(ratio, g)
        u_floor = 4
        for ell, new_floor in ((5, 6), (7, 10)):
            if not exclude_length(ell, primes, ratio, limits):
                break
            u_floor = new_floor  # e=8 is impossible because 3 divides its length.
        g = correction(primes, (*FIXED_FLOORS, u_floor))
        limits = bounds(ratio, g)
        if gap(ratio, g, limits, 4):
            excluded['gap'] += 1
        else:
            assert gap(ratio, g, limits, 6), (u, u_floor, limits)
            quartic_row(u, ratio, g, limits, products, totals)
            excluded['quartic'] += 1
    assert excluded == {'gap': 213, 'quartic': 181}
    assert [totals[k] for k in range(4)] == [142654, 270723, 81972, 10509]
    print('Exploratory conditional replay passed for 394 values of u.')
    print('213 index-gap exclusions and 181 quartic exclusions.')
    print(f'{sum(totals.values()):,} quartic cofactor and exponent pairs checked.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so that the proof checks execute.')
    main()
