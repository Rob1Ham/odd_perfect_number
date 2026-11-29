"""Replay the proposed two-high exclusion with exact arithmetic.

The input hypotheses and the outstanding Lean obligations are in research/IDEAS.md.
GNU factor supplies trial factorizations. Each factorization is multiplied back
and every prime used to exclude a supplier receives a deterministic primality check.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
from shutil import which
from subprocess import run

from five_thirds_arithmetic import sigma_power
from five_thirds_three_high_grid import geometric_error, index, limit, small_rows
from square_completion import five_thirds_completion


BOUND = 78400
TARGET_LOW = Fraction(3900, 3721)
TARGET_HIGH = Fraction(2950753, 2815321)


def check_bounds():
    # A single high prime h and all retained square sources form the core after
    # the larger high component and every square sending to it have been removed.
    rows = [(h, x) for h, x in small_rows() if h >= 29] + [(17293, 131)]
    if len(rows) != len({h for h, x in rows}):
        raise ArithmeticError("The core has two small squares with the same target")
    regular_error = geometric_error((5, 7))
    inert_error = geometric_error((7,))
    regular_cap = Fraction(625, 602)
    inert_cap = Fraction(115000, 109923)
    if limit(29)/(1-regular_error) > regular_cap or limit(23)/(1-inert_error) > inert_cap:
        raise ArithmeticError("Core with no small square exceeds its cap")
    for h, x in rows:
        if index(h, 4)*index(x, 2) <= TARGET_HIGH and limit(h)*index(x, 2)/(1-regular_error) > regular_cap:
            raise ArithmeticError(f"Core with h={h}, x={x} has an unaccounted index")
    # x=23 would force 7, and x=131 has its own row above. An inert h=23
    # cannot enter any square output, leaving the named-only case.
    if (23**2+23+1) % 7 or 131**2+131+1 != 17293:
        raise ArithmeticError("Small base exceptional values disagree")
    removed_error = Fraction(1, 280) + limit(5)*limit(7)/279
    if max(regular_cap, inert_cap) >= TARGET_LOW or regular_cap*limit(BOUND)/(1-removed_error) >= TARGET_LOW:
        raise ArithmeticError("Removing the larger high prime leaves too much abundancy")
    # If the supplier p is itself at least BOUND, the other prime must be 23.
    large_rows = [(p, x) for p, x in rows if p >= BOUND and p%5 == 1]
    least_square = min(x for p, x in large_rows)
    remaining = limit(23)*limit(BOUND)*index(least_square, 2)/(1-geometric_error((280, 7)))
    if remaining >= TARGET_LOW:
        raise ArithmeticError("A possible small row survives with a large supplier and 23")
    print(f"Large suppliers: {len(large_rows)} catalogue pairs, smallest square base {least_square}.")


def prime_sieve(bound):
    prime = bytearray([1])*bound
    prime[:2] = bytes(2)
    for p in range(2, isqrt(bound-1)+1):
        if prime[p]:
            prime[p*p::p] = bytes(len(prime[p*p::p]))
    return prime


def factorizations(values):
    factor = which("gfactor") or which("factor")
    if not factor:
        raise RuntimeError("Install GNU coreutils for the factor command")
    result = run([factor], input="\n".join(map(str, values))+"\n", text=True,
                 capture_output=True, check=True)
    outputs = []
    for number, line in zip(values, result.stdout.splitlines(), strict=True):
        left, right = line.split(":")
        factors = tuple(map(int, right.split()))
        if int(left) != number or prod(factors) != number or any(q < 2 for q in factors):
            raise ArithmeticError(f"Incomplete factorization of {number}")
        outputs.append(factors)
    return outputs


def prime_checker(sieve):
    @cache
    def verify(q):
        if q < len(sieve):
            return bool(sieve[q])
        factors, = factorizations([q-1])
        divisors = set(factors)
        if not all(verify(r) for r in divisors):
            return False
        # A unit of order q-1 certifies that q is prime. The finite base
        # search raises an error if the certificate construction fails.
        for a in range(2, min(q, 4096)):
            if pow(a, q-1, q) == 1 and all(pow(a, (q-1)//r, q) != 1 for r in divisors):
                return True
        raise ArithmeticError(f"No Lucas certificate found for {q}")
    return verify


def possible_other_high(p, q, prime_powers):
    """Return None when q leaves the other high prime wholly unrestricted."""
    if q%5 != 1 or q == p:
        raise ArithmeticError(f"Unexpected divisor {q} in the fifth block at {p}")
    if q == 61:
        return None
    if q < 23:
        return set()
    choices = {q} if q < BOUND else set()
    if q%3 == 1:
        return choices
    residual = q*q+q+1
    for base in (13, 61, p):
        while residual%base == 0:
            residual //= base
    if residual == 1:
        return None
    k = prime_powers.get(residual)
    if k is not None:
        choices.add(k)
    return choices


def supplier_witnesses(p, factors, powers):
    constrained = []
    for q in sorted(set(factors)):
        choices = possible_other_high(p, q, powers)
        if choices is not None:
            constrained.append((q, choices))
    certificates = []
    for count in (1, 2):
        for subset in combinations(constrained, count):
            if not set.intersection(*(choices for q, choices in subset)):
                certificates.append(tuple(q for q, choices in subset))
    if not certificates:
        raise ArithmeticError(f"Supplier {p} needs further investigation")
    return min(certificates, key=lambda qs: (max(qs), len(qs)))


def construction_controls():
    for p, k in ((41, 579281), (131, 973001)):
        fixed = 5*61**72*p**4*k**6
        t = 169*fixed
        divisor_sum = prod(sigma_power(q, e) for q, e in ((5, 1), (13, 2), (61, 72), (p, 4), (k, 6)))
        u = divisor_sum // gcd(2*t, divisor_sum)
        if gcd(t, u) != 1 or u%4 != 3 or five_thirds_completion(fixed) is not None:
            raise ArithmeticError(f"Unexpected square completion for p={p}, k={k}")
        print(f"Construction control ({p}, {k}): canonical part has {len(str(fixed))} digits, cofactor is 3 mod 4.")


def main():
    check_bounds()
    construction_controls()
    prime = prime_sieve(BOUND)
    suppliers = [p for p in range(31, BOUND, 10) if prime[p] and p != 61]
    blocks = [sigma_power(p, 4)//5 for p in suppliers]
    factors = factorizations(blocks)
    largest = max(q for row in factors for q in row)
    powers = {}
    for k in range(23, BOUND):
        if prime[k] and k != 61:
            value = k
            while value <= largest*largest+largest+1:
                powers[value] = k
                value *= k
    counts = Counter()
    selected = set()
    for p, row in zip(suppliers, factors, strict=True):
        witnesses = supplier_witnesses(p, row, powers)
        counts[len(witnesses)] += 1
        selected.update(witnesses)
    verify = prime_checker(prime)
    if not all(verify(q) for q in sorted(selected)):
        raise ArithmeticError("A selected witness was composite")
    print(f"Small suppliers: {len(suppliers)}, excluded by one witness: {counts[1]}, by two: {counts[2]}.")
    print(f"Certified {len(selected)} distinct prime divisors. Largest selected divisor: {max(selected)}.")


if __name__ == "__main__":
    main()
