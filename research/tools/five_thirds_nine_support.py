"""Exact checks for nine residual primes in the two-residue-prime, exact-61^4 case.

Run the preceding fourth- and eight-support certificates first. This checker
uses their seven-trillion bound before deriving a stronger one of its own.
"""

from argparse import ArgumentParser
from bisect import bisect_left, bisect_right
from functools import cache, lru_cache
from math import floor, gcd, isqrt, prod

from five_thirds_eight_support import (
    FOURTH_BASE_LIMIT, exhaust, last_base_bound, prime_table, small_base_bounds,
)
from five_thirds_fourth_support import (
    CUTOFF, FORCED, R, TARGET, abundancy, component_intervals, is_prime,
    limiting_index, sigma_power,
)


MINIMA = (29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113)
EXCLUDED_MINIMA = (53, 59, 71, 83, 89, 101, 107, 113)


def exclude_three_free(forced, exponents, largest_floor, least):
    assert len(set(forced)) == len(exponents) == 5 and max(forced) < largest_floor
    lower = prod(abundancy(p, e) for p, e in zip(forced, exponents))
    upper = prod(limiting_index(p) for p in (*forced, largest_floor))
    visits = [0] * 4

    def visit(slots, last, low, high):
        visits[slots] += 1
        if low >= TARGET:
            return
        if slots == 0:
            assert high <= TARGET, ("three-free-prime interval unresolved", forced, last, low, high)
            return
        assert high < TARGET
        start = max(last + 1, floor(low / (TARGET - low)) + 1)
        end = last_base_bound(start, lambda p: high * limiting_index(p)**slots > TARGET)
        for p in range(start + (5 - start) % 6, end + 1, 6):
            if p not in forced and is_prime(p):
                for left, right in component_intervals(p):
                    visit(slots - 1, p, low * left, high * right)

    visit(3, least - 1, lower, upper)
    return visits


def exclude_length_31():
    forced = (*FORCED, 311, 2357, 47367629)
    assert all(is_prime(p) and sigma_power(R, 30) % p == 0 for p in forced[2:])
    return exclude_three_free(forced, (16, 30, 4, 4, 4), CUTOFF, 29)


def pocklington(n, factors):
    known = prod(factors)
    assert (n - 1) % known == 0 and known**2 > n
    for q in set(factors):
        assert is_prime(q)
        assert any(pow(a, n - 1, n) == 1 and gcd(pow(a, (n - 1) // q, n) - 1, n) == 1
                   for a in (2, 3))


def lifted_roots(m, prime):
    """Lift the odd-order subgroup modulo prime, preserving each root's order."""
    h = prime - 1
    while h % 2 == 0:
        h //= 2
    factors = {29: (7,), 131: (5, 13), R: (5, 7, 307),
               5792789: (43, 33679), 5792807: (2896403,)}[prime]
    assert prod(factors) == h and all(is_prime(ell) for ell in factors)
    base = next(g for g in range(2, prime) if pow(g, h, prime) == 1
                and all(pow(g, h // ell, prime) != 1 for ell in factors))
    modulus = prime**m
    generator = pow(base, prime**(m - 1), modulus)
    assert generator % prime == base and pow(generator, h, modulus) == 1
    root = generator
    for i in range(1, h):
        assert root != 1
        yield root, h // gcd(h, i)
        root = root * generator % modulus
    assert root == 1


def least_nontrivial_root(m, prime=R):
    return min(root for root, _ in lifted_roots(m, prime))


def check_joint_supplier():
    # Orders at 131 of the possible least primes. Length divisible by five
    # at 41 or 53 would force the forbidden output 5 or 11 respectively.
    for p, order in zip((29, 41, 47, 53), (130, 65, 26, 5)):
        assert next(i for i in range(1, 131) if pow(p, i, 131) == 1) == order
    assert sigma_power(41, 4) % 5 == 0 and sigma_power(53, 4) % 11 == 0
    assert least_nontrivial_root(3, 131) > 20903
    assert least_nontrivial_root(5, 131) > 17378379
    assert least_nontrivial_root(16, 131) > 2 * 10**31
    assert least_nontrivial_root(7, 131) > 3 * 10**13
    for mask in range(64):
        j = mask.bit_count()  # residue-one choices for b,c,u,x,y,P
        smaller = [0 if mask & (1 << i) else w for i, w in enumerate((2, 2, 4, 15, 15))]
        lengths = sum(j - 1 if mask & (1 << i) else j // 2 for i in range(5))
        assert sum(smaller[:3]) + max(smaller[3:]) + lengths <= 33 < 35
        if not (mask & 24):  # x and y both have nontrivial base terms
            assert sum(smaller[:3]) + lengths <= 13
    assert 35 - 13 - 15 == 7
    assert limiting_index(3 * 10**13)**3 < limiting_index(CUTOFF)
    # The four-free-base search in the first certificate gives this sole list.
    assert all(pow(p, 65, 131) == 130 for p in (29, 251, 5231))
    p = 5792789
    assert p % 131 != 1 and pow(p, 65, 131) == 1 and pow(p, 65, 131**2) != 1
    assert 1 + 15 + 15 < 35
    # If 7*307 were the order at R, required 131-supply forces either length
    # factor 5, already excluded alongside 7*307, or a third factor 13 or 131.
    for third in (13, 131):
        orders = (7, 307, third, 7 * 307, 7 * third, 307 * third, 7 * 307 * third)
        assert all(12 % d and 60 % d for d in orders)
        assert len(set(orders)) + 2 > 8


@cache
def weight_at_131(p):
    """None means residue one, -1 means no supply, otherwise the base valuation."""
    if p % 131 == 1:
        return None
    if pow(p, 65, 131) != 1:
        return -1
    weight = 1
    while pow(p, 65, 131**(weight + 1)) == 1:
        weight += 1
    return weight


@cache
def smaller_supplier_capacity(b_weight, c_weight, u_weight, u_may_lift):
    maximum = 0
    for mask in range(16):  # which of u,x,y,P are residue-one
        weights = [b_weight, c_weight]
        weights += [None if mask & (1 << i) else w for i, w in enumerate((u_weight, 6, 15))]
        p_is_one = bool(mask & 8)
        j = weights.count(None) + p_is_one
        can_lift = (False, False, weights[2] is None and u_may_lift,
                    weights[3] is None, weights[4] is None)
        j2 = sum(can_lift) + p_is_one
        total = 0
        for w, lift in zip(weights, can_lift):
            if w is None:
                total += min(j - 1, 1 + j2 - lift)
            elif w >= 0:
                total += w + min(j // 2, 1 + j2 // 2)
        maximum = max(maximum, total)
    return maximum


def check_131_multiplicity():
    # If x >= 3*10^13 the earlier four-free-base result fixes a,b,c,u.
    # Only u,x,y can then supply outside P, and u has non-one weight one.
    for mask in range(8):
        j = mask.bit_count()
        others = 1 + j // 2
        for i in (0, 1):
            others += (j - 1) if mask & (1 << i) else (15 + j // 2)
        assert others <= 31
    # With x smaller, its non-one base weight is <=6. Compute the other
    # source capacities on every feasible (a,b,c) prefix with its upper u.
    levels = {m: least_nontrivial_root(m, 131) for m in (3, 4, 5)}
    maxima = {}
    for least in (29, 41, 47, 53):
        maximum = 0

        def check_prefix(b, c, bound):
            nonlocal maximum
            assert c < 4 * 131**2 + 1 and bound < levels[5]
            u_weight = 4 if bound >= levels[4] else (3 if bound >= levels[3] else 2)
            capacity = smaller_supplier_capacity(weight_at_131(b), weight_at_131(c), u_weight,
                                                 bound >= 4 * 131**2 + 1)
            maximum = max(maximum, capacity)

        small_base_bounds(least, remaining_slots=5, fourth_bound=check_prefix)
        maxima[least] = maximum
    assert maxima == {29: 31, 41: 29, 47: 29, 53: 29}
    for ell in (5, 7, 307):
        # 131^4 * ell has nine nontrivial divisor orders. If P is 1 mod
        # 131, neither 131 nor 13 can be selected.
        assert 12 % ell and (4 + 1) * 2 - 1 > 8
        # Once P is non-one at 131, every 131-power order needs an extra
        # target. A length multiple of 131^3 * ell would require ten.
        assert (3 + 1) * 2 - 1 + 3 > 9
    return maxima


def check_joint_residues():
    small, large = 131**2, R**35
    orders = {5, 7, 35, 307, 1535}
    left = [z for z, d in lifted_roots(35, R) if d in orders]
    right = [z for z, d in lifted_roots(2, 131) if d in (5, 13, 65)]
    assert (len(left), len(right)) == (1564, 64)
    combined = large * small
    inverse = pow(large, -1, small)
    inverse_six = pow(combined, -1, 6)
    minimum = 6 * combined
    for a in left:
        for b in right:
            z = a + large * (((b - a) * inverse) % small)
            z += combined * (((5 - z) * inverse_six) % 6)
            assert z % large == a and z % small == b and z % 6 == 5 and 0 < z < 6 * combined
            minimum = min(minimum, z)
    assert minimum > 10**151
    return minimum


def check_largest_prime():
    # The preceding certificates exclude prime length divisors below 31.
    # For length 43 use one large certified prime factor of q-1 (Pocklington).
    q = 111011389274226241
    factor = 30910682659
    pocklington(q, (factor,))
    for ell, output in ((37, 7802191), (41, 5659), (43, q), (47, 2539)):
        assert (output == q or is_prime(output)) and output % 3 == 1
        assert output not in (13, 61) and sigma_power(R, ell - 1) % output == 0
    for ell, output in ((17, 291092780479), (19, 571), (23, 139), (29, 3307)):
        assert is_prime(output) and output % 3 == 1 and output not in (13, 61)
        assert sigma_power(131, ell - 1) % output == 0
    # The entire length-31 block at 131 is a forbidden prime. Supply a
    # factored part of its predecessor large enough for Pocklington.
    output = sigma_power(131, 30)
    small_factors = (2, 2, 3, 3, 5, 7, 11, 31, 61, 131, 811, 2971, 6451, 7561, 17293, 973001)
    assert output % 3 == 1
    pocklington(output, small_factors)

    bounds = [small_base_bounds(a, remaining_slots=5) for a in MINIMA]
    b, c, d = map(max, zip(*bounds))
    assert b < R and c < R and d < 30_222_405
    root_minima = {m: least_nontrivial_root(m) for m in (2, 3, 14)}
    assert root_minima[2] > max(c, b, *MINIMA)
    assert root_minima[3] > d and root_minima[14] > 10**56
    # a,b,c cannot be one modulo R. Each base that is one modulo R removes
    # its base weight; all seven length terms together add at most 6 per such base.
    for mask in range(16):
        weights = (2, 13, 13, 13)
        non_one = 3 + sum(w for i, w in enumerate(weights) if not mask & (1 << i))
        assert non_one + 6 * mask.bit_count() <= 48 < 51
    # Two such primes at the previous eight-prime cutoff fit within the
    # single reserved factor used by both eight-prime interval searches.
    assert limiting_index(2 * 10**31)**2 < limiting_index(10**31)
    return (b, c, d), root_minima


def check_length_filters_at_minimum_53():
    for base, exponent, factors in (
        (53, 10, (2, 3, 3, 3, 11, 53, 131, 2011, 3851, 5581)),
        (89, 6, (2, 3, 3, 3, 5, 7, 89, 373, 8011)),
    ):
        output = sigma_power(base, exponent)
        assert output % 3 == 1 and output not in (13, 61)
        pocklington(output, factors)
    q, s = 3297113, 11681692691969
    assert is_prime(q) and is_prime(s) and sigma_power(53, 12) == 13 * q * s
    return exclude_three_free((*FORCED, 53, q, s), (30, 52, 12, 4, 4), 10**56, 53)


def check_largest_supplier():
    # Requires the preceding exclusion of all least primes >= 59.
    h = (R - 1) // 2
    assert all(pow(p, h, R) == R - 1 for p in (29, 41, 47, 53, 131))
    assert least_nontrivial_root(9) > 2 * 10**31
    # Three primes this large fit the reserved factor of the earlier
    # four-free-base search. Its sole small list then undershoots T.
    fixed = (*FORCED, 29, 251, 5231, 5792789)
    assert limiting_index(2 * 10**14)**3 < limiting_index(CUTOFF)
    fixed_upper = prod(limiting_index(p) for p in fixed)
    assert fixed_upper * limiting_index(2 * 10**14)**2 * limiting_index(10**56) < TARGET
    assert least_nontrivial_root(5) > 2 * 10**14
    for mask in range(8):
        j = mask.bit_count()
        lost = sum(w for i, w in enumerate((2, 8, 8)) if mask & (1 << i))
        assert 20 - lost + 5 * (j + 1) <= 28 < 51  # P cannot be residue-one
        assert 20 - lost + 4 * j <= 22             # contribution outside P
        assert 20 - lost + 5 * j <= 23             # outside base terms plus all lengths
        # At a non-one source, a power of R in the length consumes TWO
        # targets per order by Ljunggren and parity of the cyclotomic block.
        all_length_weights = (6 - j) * (j // 2) + j * max(0, j - 1)
        assert 20 - lost + all_length_weights <= 20
        refined_loss = sum(w for i, w in enumerate((2, 4, 8)) if mask & (1 << i))
        assert 16 - refined_loss + all_length_weights <= 16
    assert 51 - 16 == 35
    # If 5*7*307 divides L_P there are seven nontrivial divisor orders.
    # The orders 7 and 307 each need a second primitive target. Of the
    # potential targets 13,61,131, only the last two accept any order,
    # and both admit only order 5 among these seven.
    orders = (5, 7, 307, 35, 1535, 2149, 10745)
    assert [d for d in orders if 12 % d == 0] == []
    assert all([d for d in orders if (p - 1) % d == 0] == [5] for p in (61, 131))
    assert len(orders) + 2 == 9 and 8 - 1 + 1 < 9
    minimum = least_nontrivial_root(35)
    assert minimum > 10**130
    return minimum


def check_forced_length_shapes(table):
    # Neither forced component can receive from the other. The even order at
    # R excludes 131; order 65 at 131 would require a forbidden length factor 5.
    assert pow(131, (R - 1) // 2, R) == R - 1
    assert pow(R, 65, 131) == 1 and all(pow(R, e, 131) != 1 for e in (5, 13))
    assert (131 - 1) == 2 * 5 * 13 and R - 1 == 2 * 5 * 7 * 307
    assert is_prime(307) and 307 % 3 == 1 and sigma_power(R, 306) % 307 == 0
    assert sigma_power(131, 12) % 79 == 0
    # Geometric sums of the two forced components have only residual outputs.
    # Different orders use different output primes. At a prime-power order
    # the square-repunit theorem and parity modulo 3 give at least two.
    limit = 100_000
    prime_bound = 240
    baseline = prod(limiting_index(p) for p in (29, *FORCED))
    assert baseline * prod(limiting_index(2 * prime_bound**i + 1)**2 for i in (1, 2, 3)) < TARGET
    free_primes = [q for q in range(29, limit, 6) if table[q] and q not in FORCED]
    counts = {}
    for base in FORCED:
        checked = 0
        for ell in range(5, prime_bound):
            if not table[ell] or (base - 1) % ell == 0:
                continue
            groups = []
            for i in (1, 2, 3):
                order = ell**i
                groups.append([q for q in range(order + 1, limit, order)
                               if table[q] and pow(base, order, q) == 1
                               and pow(base, order // ell, q) != 1])
            checked += 1
            known = {q for group in groups for q in group}
            if any(q < 29 or q % 3 != 2 or q in FORCED for q in known):
                continue
            used = sum(max(2, len(group)) for group in groups)
            if used > 7:
                continue
            lower = abundancy(131, 16) * abundancy(R, 30) * prod(abundancy(q, 4) for q in known)
            upper = prod(limiting_index(q) for q in (*FORCED, *known))
            upper *= limiting_index(limit)**(used - len(known))
            if used == 7:
                assert not lower < TARGET < upper, (base, ell, known)
                continue
            assert used == 6
            # One last free prime, including every value beyond the sieve.
            for q in free_primes:
                if q in known:
                    continue
                if upper * limiting_index(q) <= TARGET:
                    break
                assert lower * abundancy(q, 4) >= TARGET, (base, ell, q)
            assert lower >= TARGET or upper * limiting_index(limit) <= TARGET
        counts[base] = checked
    return counts


def segmented_primes(table):
    """Generate 5 mod 6 primes in larger prefix intervals using a bounded cache."""
    width = 600_000

    @lru_cache(maxsize=64)
    def block(number):
        first = number * width + 5
        last = first + width - 6
        assert isqrt(last) < len(table), ("missing sieving primes", last)
        entries = bytearray([1]) * (width // 6)
        for q in range(5, isqrt(last) + 1, 2):
            if not table[q]:
                continue
            start = (-first * pow(6, -1, q)) % q
            # Begin striking at q² or later, preserving q itself.
            step_count = max(0, (q*q - first - 6*start + 6*q - 1) // (6*q))
            start += q * step_count
            if start < len(entries):
                entries[start::q] = bytes((len(entries) - 1 - start) // q + 1)
        return [first + 6*i for i, prime in enumerate(entries) if prime]

    def primes_in(start, end):
        for number in range(start // width, end // width + 1):
            primes = block(number)
            for i in range(bisect_left(primes, start), bisect_right(primes, end)):
                yield primes[i]

    return primes_in


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that the certificate checks execute.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--least", type=int, choices=MINIMA,
                        help="Run the prime-interval search for one chosen minimum.")
    only = parser.parse_args().least
    print("Excluded 31 as a length divisor at 21491. Visits:", exclude_length_31(), flush=True)
    print("Verified P > 10^56. Prefix bounds and least roots:", check_largest_prime(), flush=True)
    print("At minimum 53, excluded length factors 11 and 13 at 53; three-free visits:",
          check_length_filters_at_minimum_53(), flush=True)
    table = prime_table(FOURTH_BASE_LIMIT)
    print("Excluded prime cubes at both forced bases:", check_forced_length_shapes(table), flush=True)
    primes = [p for p in range(29, len(table), 6) if table[p] and p not in FORCED]
    extend = segmented_primes(table)
    for least in ((only,) if only is not None else reversed(EXCLUDED_MINIMA)):
        filters = None
        trial = (48_037_081,)
        if least == 53:
            filters = {53: (11, 13), 89: (7,)}
            trial += tuple(q for q in range(301, 4000, 2) if table[q])
        counts = exhaust(least, table, primes, remaining_slots=5, larger_primes=extend,
                         extra_forbidden=trial, fixed_exponents=(36, 52), largest_floor=10**56,
                         excluded_lengths=filters)
        print(f"Excluded least prime {least}: {counts[0]} last-slot visits, {counts[1]} splits.", flush=True)
    if only is None:
        print("Largest prime supplies at least 35 copies of 21491; least nontrivial lift:",
              check_largest_supplier())
        check_joint_supplier()
        print("Small-x supply capacities at 131:", check_131_multiplicity())
        print("The largest prime supplies at least four copies of 131. Order 2149 at 21491 is excluded.")
        print("Least representative of the 100,096 joint residue classes:", check_joint_residues())
