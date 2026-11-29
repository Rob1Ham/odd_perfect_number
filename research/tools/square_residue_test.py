"""Test the perfectness congruence for an odd core with a coprime square tail.

Give a modulus and either the odd core itself or the pair C, sigma(C).
The latter option accepts residues and avoids factoring a potentially large core.
"""

import argparse
from collections import deque
from math import gcd, prod

from five_thirds_arithmetic import prime_by_trial_division, sigma_power
from square_completion import factorization


def normalized_tail_factors(modulus):
    """Attainable sigma(U)/U residues for tail primes coprime to modulus."""
    reached = {1 % modulus}
    # After dividing out q², a square contributes 1 + q⁻¹ + q⁻².
    # Inverses run over all units. Each use of a residue can use a fresh prime.
    generators = {(1 + a + a*a) % modulus for a in range(modulus) if gcd(a, modulus) == 1}
    for generator in sorted(generators):
        if generator in reached:
            continue
        frontier = {(x * generator) % modulus for x in reached} - reached
        while frontier:
            reached.update(frontier)
            frontier = {(x * generator) % modulus for x in frontier} - reached
    return reached


def exceptional_pairs(core, modulus, modulus_primes):
    """Include each available odd prime divisor of the modulus at most once."""
    pairs = {(1 % modulus, 1 % modulus)}
    for q in modulus_primes:
        if q != 2 and core % q:
            pairs.update({(u*q*q % modulus, s*(q*q + q + 1) % modulus) for u, s in pairs})
    return pairs


def has_square_tail(core, core_sum, modulus, modulus_primes, factors):
    for tail, tail_sum in exceptional_pairs(core, modulus, modulus_primes):
        target = (2 * core * tail) % modulus
        coefficient = (core_sum * tail_sum) % modulus
        if any(coefficient * x % modulus == target for x in factors):
            return True
    return False


def check():
    # Independent two-coordinate search, retaining the input and its divisor sum
    # separately and adjoining each nonunit prime by a single optional step.
    from itertools import combinations

    cases = 0
    for modulus in range(1, 36):
        one = (1 % modulus, 1 % modulus)
        full = {one}
        queue = deque(full)
        generators = {(a*a % modulus, (1 + a + a*a) % modulus)
                      for a in range(modulus) if gcd(a, modulus) == 1}
        while queue:
            u, s = queue.popleft()
            for v, t in generators:
                item = (u*v % modulus, s*t % modulus)
                if item not in full:
                    full.add(item)
                    queue.append(item)
        primes = factorization(modulus)
        factors = normalized_tail_factors(modulus)
        for core in range(modulus):
            extras = [p for p in primes if p != 2 and core % p]
            reachable = set()
            for k in range(len(extras) + 1):
                for subset in combinations(extras, k):
                    v = prod(q*q for q in subset)
                    t = prod(1+q+q*q for q in subset)
                    reachable.update((u*v % modulus, s*t % modulus) for u, s in full)
            for core_sum in range(modulus):
                direct = any((core_sum*s - 2*core*u) % modulus == 0 for u, s in reachable)
                assert direct == has_square_tail(core, core_sum, modulus, primes, factors)
                cases += 1
    for modulus, core, core_sum, expected in [(5, 5, 6, False), (4, 7, 8, False),
                                               (9, 5, 6, True), (21411, 5, 6, False)]:
        assert has_square_tail(core, core_sum, modulus, factorization(modulus),
                               normalized_tail_factors(modulus)) == expected
    # The generated unit group is full mod 7, but two factors miss 5.
    image7 = {(a*a+a+1) % 7 for a in range(1, 7)} - {0}
    assert image7 == {1, 3, 6} and 5 not in {a*b % 7 for a in image7 for b in image7}
    assert 19 % 6 == 1 and 19 % 7 == 5 and gcd(19, 42) == 1
    # The empty tail passes every test through ten, and 41² passes the test
    # at 41. An exact single factor of 41 in the core sum prevents any tail
    # of pure three-power lengths from passing the test at 41².
    c, p, r = 2521, 5039, 41
    assert all(prime_by_trial_division(q) for q in (c, p, r))
    core = c * p**4
    core_sum = (c + 1) * sigma_power(p, 4)
    assert all((core_sum - 2*core) % m == 0 for m in range(1, 11))
    assert (core_sum % 2520, 2*core % 2520) == (2, 2)
    assert (core_sum % (r*r), 2*core % (r*r)) == (943, 1425)
    assert r % 3 == 2 and core_sum % r == 0 and core % r and core_sum % (r*r)
    assert (core_sum * sigma_power(r, 2) - 2*core*r*r) % r == 0
    assert not has_square_tail(core, core_sum, r*r, [r], normalized_tail_factors(r*r))
    # The same change of core in the exact-five case. The empty tail passes
    # all tests through eight even after appending the additional fourth power.
    old = 5 * 3**8 * 61**14
    old_sum = 6 * sigma_power(3, 8) * sigma_power(61, 14)
    p = 10079
    assert all(prime_by_trial_division(q) for q in (61, p))
    changed = old * p**4
    changed_sum = old_sum * sigma_power(p, 4)
    assert (old % 840, old_sum % 840) == (changed % 840, changed_sum % 840) == (285, 570)
    assert (changed % 121, changed_sum % 121, (2*changed) % 121) == (108, 22, 95)
    assert not has_square_tail(changed, changed_sum, 121, [11], normalized_tail_factors(121))
    # A prime absent from 6*C*sigma(C) can still be essential in a
    # composite test. The prime q forced by sigma(C) supplies 7³.
    c, q, r = 31193, 1733, 7
    assert all(prime_by_trial_division(n) for n in (c, q, r, 601))
    assert c + 1 == 18*q and gcd(6*c*(c+1), r) == 1
    assert sigma_power(q, 2) == r**3 * 8761
    # At both maximal proper divisors there is an actual passing square tail.
    for m, bases in ((q*r*r, (q, r)), (r**3, (601,))):
        u = prod(p*p for p in bases)
        su = prod(sigma_power(p, 2) for p in bases)
        assert gcd(c, u) == 1 and ((c+1)*su - 2*c*u) % m == 0
    print(f"Both residue calculations agree on {cases:,} pairs over moduli 1 through 35.")
    print("The moduli 5 and 21411 reject the core 5; modulus 9 admits an odd square tail.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modulus", type=int)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--core", type=int)
    modes.add_argument("--residues", type=int, nargs=2, metavar=("C", "SIGMA"))
    modes.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
        return
    if args.modulus is None or args.modulus < 1:
        parser.error("--modulus must be positive")
    if args.core is not None:
        core = args.core
        if core <= 1 or core % 2 == 0:
            parser.error("--core must be odd and greater than one")
        core_sum = prod(sigma_power(p, e) for p, e in factorization(core).items())
    else:
        core, core_sum = args.residues
        if args.modulus % 2 == 0 and core % 2 == 0:
            parser.error("an odd core cannot have an even residue modulo an even modulus")
    modulus = args.modulus
    passed = has_square_tail(core, core_sum, modulus, factorization(modulus),
                             normalized_tail_factors(modulus))
    result = "admits" if passed else "excludes"
    print(f"The pair ({core % modulus}, {core_sum % modulus}) modulo {modulus} {result} an odd square-tail solution.")


if __name__ == "__main__":
    main()
