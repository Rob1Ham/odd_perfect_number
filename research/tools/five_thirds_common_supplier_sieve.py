"""Measure the ordinary index below 500,000 with one common high supplier.

Every deletion uses an already excluded prime divisor of a required square or
fifth-power sum. The final reciprocal bound is integer arithmetic. This replay
is separate from the Lean audit.
"""
from collections import defaultdict, deque
from functools import cache
from math import gcd, isqrt, prod

from five_thirds_two_high_suppliers import factorizations, prime_sieve


def order_roots(prime, order):
    if (prime - 1) % order:
        return ()
    for seed in range(2, prime):
        root = pow(seed, (prime - 1) // order, prime)
        if root != 1:
            roots = tuple(pow(root, i, prime) for i in range(1, order))
            assert all(t != 1 and pow(t, order, prime) == 1 for t in roots)
            return roots
    raise ArithmeticError(f"No root of order {order} at {prime}")


def exclude_roles(limit, primes):
    absent = bytearray(limit + 1)
    no_square = bytearray(limit + 1)
    no_supplier = bytearray(limit + 1)
    pending = deque(p for p in range(7, 1001) if primes[p])
    for p in pending:
        absent[p] = 1
    while pending:
        r = pending.popleft()
        for order, blocked in ((3, no_square), (5, no_supplier)):
            for root in order_roots(r, order):
                for q in range(root, limit + 1, r):
                    if q < 7 or not primes[q] or blocked[q]:
                        continue
                    blocked[q] = 1
                    if no_square[q] and (q <= 10000 or q % 15 != 1 or no_supplier[q]):
                        if not absent[q]:
                            absent[q] = 1
                            pending.append(q)
    return absent, no_square


def measure():
    limit, endpoint, scale = 2_000_000, 500_000, 10**9
    primes = prime_sieve(limit + 1)
    divisors = [p for p in range(2, endpoint + 1) if primes[p]]

    @cache
    def certify(r):
        if r <= limit:
            return bool(primes[r])
        last = isqrt(r)
        assert last <= endpoint
        for divisor in divisors:
            if divisor > last:
                break
            if r % divisor == 0:
                return False
        return True

    absent, no_square = exclude_roles(limit, primes)
    mask = prod(r for r in range(7, 50_001) if absent[r])
    inputs = [q for q in range(1001, endpoint + 1)
              if primes[q] and not absent[q] and not no_square[q]]
    ordinary = []
    by_supplier = defaultdict(list)
    for offset in range(0, len(inputs), 300):
        group = inputs[offset:offset + 300]
        rows = factorizations([q*q + q + 1 for q in group])
        for q, factors in zip(group, rows, strict=True):
            targets = set(factors) - {3}
            if not all(certify(r) for r in targets):
                raise ArithmeticError(f"Uncertified output at {q}")
            if any(r <= limit and absent[r] for r in targets):
                raise ArithmeticError(f"Missing reverse deletion at {q}")
            required = [r for r in targets
                        if (r <= limit and no_square[r]) or gcd(r*r + r + 1, mask) > 1]
            if not required:
                ordinary.append(q)
            elif len(required) == 1:
                r = required[0]
                if r > 10000 and r % 15 == 1 and gcd(r**4 + r**3 + r*r + r + 1, mask) == 1:
                    by_supplier[r].append(q)

    def reciprocal_ceiling(bases):
        return sum((scale + q - 1) // q for q in bases)

    largest = max(by_supplier, key=lambda r: reciprocal_ceiling(by_supplier[r]))
    bound = reciprocal_ceiling(ordinary) + reciprocal_ceiling(by_supplier[largest])
    print("Inputs after reverse propagation:", len(inputs))
    print("Inputs with no required supplier and distinct required suppliers:", len(ordinary), len(by_supplier))
    print("Largest supplier row and scaled reciprocal bound:", largest, bound, scale)
    # The limiting index product is at most 1/(1-sum 1/q) on this interval.
    assert (len(inputs), len(ordinary), len(by_supplier), largest) == (5767, 1367, 434, 1024921)
    assert bound == 23_161_168
    assert 1000 * scale < 1024 * (scale - bound)


if __name__ == "__main__":
    measure()
