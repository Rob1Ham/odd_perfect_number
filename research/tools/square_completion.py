"""Reconstruct a product of distinct prime squares with a given deficient index.

Use --index A/B for a rational abundancy or --prefix S for an odd perfect
completion S*U with gcd(S,U)=1. --canonical additionally requires every
component already in S to have exponent different from two. Use --three-free S
for the direct test when 3 does not divide the completed number, or --five-thirds F
when the components at 5, 3, and 13 are exactly 5, 9, and 169. No size bound
on U or on its primes is an input.
Use --local-modulus C to compute a finite congruence test for odd completions
of a specified core, including abundant candidates. Trial division can be
expensive on large arguments.
"""

import argparse
from fractions import Fraction
from math import gcd, isqrt, lcm, prod

from five_thirds_arithmetic import sigma_power
from five_thirds_witness_search import least_factor_within


def smallest_prime(n):
    if n % 2 == 0:
        return 2
    return least_factor_within(n, n)


def factorization(n):
    factors = {}
    while n > 1:
        p = smallest_prime(n)
        exponent = 0
        while n % p == 0:
            n //= p
            exponent += 1
        factors[p] = exponent
    return factors


def valuation_three(n):
    exponent = 0
    while n % 3 == 0:
        exponent += 1
        n //= 3
    return exponent


def square_completion(index):
    """Return the forced square bases in selection order, or None."""
    if not 0 < index < 2:
        raise ValueError("The target index must be positive and less than two")
    if index < 1:
        return None
    limit = len(factorization(index.denominator)) + valuation_three(index.numerator) + 3
    root = 1
    path = []
    while index != 1:
        if len(path) == limit or index < 1 or index.denominator == 1:
            return None
        if gcd(index.denominator, root) != 1:
            return None
        p = smallest_prime(index.denominator)
        path.append(p)
        root *= p
        index /= Fraction(sigma_power(p, 2), p*p)
    return tuple(path)


def perfect_completion(prefix, *, odd=True, canonical=False):
    """Return a perfect integer with prefix as a full coprime factor, or None."""
    if prefix <= 1:
        raise ValueError("The specified prefix must exceed one")
    if odd and prefix % 2 == 0:
        return None
    factors = factorization(prefix)
    if canonical and 2 in factors.values():
        return None
    prefix_sum = prod(sigma_power(p, e) for p, e in factors.items())
    target = Fraction(2*prefix, prefix_sum)
    path = square_completion(target)
    if path is None:
        return None
    root = prod(path)
    if gcd(prefix, root) != 1 or (odd and root % 2 == 0):
        return None
    candidate = prefix * root**2
    total = prefix_sum * prod(sigma_power(p, 2) for p in path)
    if total != 2*candidate:
        raise ArithmeticError("The resulting components failed the perfectness identity")
    return candidate


def local_completion_modulus(core, *, odd=True):
    """Return (modulus, forced square bases, perfect prefix or None).

    Congruent candidates must contain each forced square as a full component.
    A missing copy of a prime in twice the prefix forces a new square, or
    contradicts coprimality. The test at three bounds the number of forced
    bases one modulo three. All inert forced bases divide the initial sum.
    """
    if core <= 1:
        raise ValueError("The specified prefix must exceed one")
    if odd and core % 2 == 0:
        return 1, (), None
    prefix = core
    total = prod(sigma_power(p, e) for p, e in factorization(core).items())
    cap_three = valuation_three(core) if core % 3 == 0 else 2
    # At most one base is 3, and omega(total) <= log2(total).
    max_steps = total.bit_length() + 1 + cap_three
    path = []
    modulus = 1
    while total != 2 * prefix:
        if valuation_three(total) > cap_three:
            return lcm(modulus, 3**(cap_three + 1)), tuple(path), None
        outstanding = total // gcd(total, 2 * prefix)
        if outstanding == 1:
            raise ArithmeticError("Only a perfect prefix can have no outstanding prime")
        q = smallest_prime(outstanding)
        test = q
        while (2 * prefix) % test == 0:
            test *= q
        modulus = lcm(modulus, test)
        if prefix % q == 0 or (odd and q == 2):
            return modulus, tuple(path), None
        path.append(q)
        if len(path) > max_steps:
            raise ArithmeticError("Forced-square count exceeded the core's capacity")
        prefix *= q*q
        total *= sigma_power(q, 2)
    return modulus, tuple(path), prefix


def direct_completion(prefix, *, odd=True, three_free=False):
    """Complete by squares of primes congruent to zero or two modulo three."""
    if prefix <= 1:
        raise ValueError("The specified prefix must exceed one")
    if (three_free and prefix % 3 == 0) or (odd and prefix % 2 == 0):
        return None
    prefix_sum = prod(sigma_power(p, e) for p, e in factorization(prefix).items())
    tail = prefix_sum // gcd(2*prefix, prefix_sum)
    if (three_free and tail % 3 == 0) or (odd and tail % 2 == 0) or gcd(prefix, tail) != 1:
        return None
    root = isqrt(tail)
    if root*root != tail:
        return None
    factors = factorization(root)
    if any(e != 1 or p % 3 == 1 for p, e in factors.items()):
        return None
    tail_sum = prod(sigma_power(p, 2) for p in factors)
    if prefix_sum*tail_sum != 2*prefix*tail:
        return None
    return prefix*tail


def five_thirds_completion(fixed):
    """Complete a canonical part F in the exact 5, 3², 13² branch."""
    if fixed <= 1:
        raise ValueError("The canonical part must exceed one")
    if gcd(fixed, 2*3*13) != 1 or fixed % 5 != 0 or fixed % 25 == 0:
        return None
    if 2 in factorization(fixed).values():
        return None
    result = direct_completion(169*fixed)
    return result if result is not None and result % 9 == 0 else None


def check():
    assert local_completion_modulus(5) == (21_411, (3, 13, 61), None)
    assert local_completion_modulus(7) == (4, (), None)
    assert local_completion_modulus(7, odd=False) == (4, (2,), 28)
    assert local_completion_modulus(28, odd=False) == (1, (), 28)
    expected = {
        Fraction(1): (),
        Fraction(97, 61): (61, 3, 13),
        Fraction(1817754406857, 1808113204921): (631, 307, 2131),
        Fraction(31, 25)**2: None,
    }
    for index, bases in expected.items():
        if square_completion(index) != bases:
            raise ArithmeticError(f"Unexpected forced bases for {index}")
    checked = 0
    for root in range(1, 501):
        factors = factorization(root)
        if any(e != 1 for e in factors.values()):
            continue
        n = root*root
        sigma = root + sum(d+n//d for d in range(1, isqrt(n)) if n % d == 0)
        index = Fraction(sigma, n)
        if index >= 2:
            continue
        actual = square_completion(index)
        if actual is None or prod(actual) != root:
            raise ArithmeticError(f"Missed the directly counted root {root}")
        checked += 1
    if perfect_completion(7, odd=False) != 28 or perfect_completion(7) is not None:
        raise ArithmeticError("Failed to distinguish the even perfect control")
    controls = [(s, n) for s in range(3, 20002, 2)
                if (n := perfect_completion(s, odd=False)) is not None]
    if controls != [(7, 28)]:
        raise ArithmeticError(f"Unexpected result in the specified-part scan: {controls}")
    if perfect_completion(28, odd=False, canonical=True) is not None:
        raise ArithmeticError("Accepted the noncanonical fixed part 28")
    for prefix in range(2, 2002):
        for odd in (True, False):
            completed = perfect_completion(prefix, odd=odd)
            expected = completed if completed is not None and completed % 3 else None
            if direct_completion(prefix, odd=odd, three_free=True) != expected:
                raise ArithmeticError(f"Three-free reconstruction disagrees at {prefix}, odd={odd}")
    if direct_completion(7, odd=False, three_free=True) != 28 or direct_completion(496, odd=False, three_free=True) != 496:
        raise ArithmeticError("Failed the nonempty or empty three-free tail control")
    if direct_completion(241, three_free=True) is not None:
        raise ArithmeticError("Accepted 241 with forced square tail 121 despite its failed balance")
    for fixed in [5, 25, 5*11**2, 5*61**4, 5*61**6, 5*61**10, 5*61**12]:
        if five_thirds_completion(fixed) is not None:
            raise ArithmeticError(f"Unexpected five-thirds completion of {fixed}")
    checked_fixed = 0
    for fixed in range(5, 20002, 10):
        if fixed % 25 == 0 or gcd(fixed, 39) != 1 or 2 in factorization(fixed).values():
            continue
        completed = perfect_completion(fixed, canonical=True)
        if completed is not None:
            powers = factorization(completed)
            if (powers.get(5), powers.get(3), powers.get(13)) != (1, 2, 2):
                completed = None
        if five_thirds_completion(fixed) != completed:
            raise ArithmeticError(f"Five-thirds reconstruction disagrees for canonical part {fixed}")
        checked_fixed += 1
    print(f"Checked both five-thirds decisions on {checked_fixed} eligible canonical parts through 20,001.")
    if direct_completion(6, odd=False) != 6:
        raise ArithmeticError("Lost the perfect multiple-of-three empty-tail control")
    print("Verified the direct three-free decision against the general decision for both parity settings on 2 through 2,001.")
    print("Checked 10,000 odd specified parts through 20,001; the parity-unrestricted output was 7·4=28.")
    print(f"Verified {checked} attained indices by direct divisor sums, both forced-order controls, the repeated-prime rejection, and 7·2²=28.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--index", type=Fraction, metavar="A/B")
    mode.add_argument("--local-modulus", type=int, metavar="C")
    mode.add_argument("--prefix", type=int, metavar="S")
    mode.add_argument("--canonical", type=int, metavar="S")
    mode.add_argument("--three-free", type=int, metavar="S")
    mode.add_argument("--five-thirds", type=int, metavar="F")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    elif args.local_modulus is not None:
        core = args.local_modulus
        if core <= 1:
            parser.error("The specified core must exceed one")
        modulus, path, completed = local_completion_modulus(core)
        print(f"Core {core}, modulus {modulus}, forced square bases {path}")
        if completed is None:
            print("No odd coprime square tail satisfies the perfectness congruence at this modulus.")
        else:
            print(f"Every passing odd candidate contains the perfect prefix {completed}.")
    elif args.index is not None:
        if not 0 < args.index < 2:
            parser.error("--index must be positive and less than two")
        path = square_completion(args.index)
        if path is None:
            print(f"No product of distinct prime squares has index {args.index}.")
        else:
            print(f"U={prod(path)**2}, square bases in selection order={path}")
    elif args.five_thirds is not None:
        fixed = args.five_thirds
        if fixed <= 1:
            parser.error("The canonical part must exceed one")
        n = five_thirds_completion(fixed)
        if n is None:
            print(f"No odd perfect number with canonical part F={fixed} and exact components 5, 9, 169.")
        else:
            print(f"Five-thirds odd perfect completion N={n}.")
    elif args.three_free is not None:
        prefix = args.three_free
        if prefix <= 1:
            parser.error("The specified part must exceed one")
        n = direct_completion(prefix, three_free=True)
        if n is None:
            print(f"No three-free odd perfect completion with specified part S={prefix} by coprime distinct prime squares.")
        else:
            print(f"Three-free odd perfect completion N={n}, U={n//prefix}.")
    else:
        prefix = args.prefix if args.prefix is not None else args.canonical
        if prefix <= 1:
            parser.error("The specified part must exceed one")
        canonical = args.canonical is not None
        n = perfect_completion(prefix, canonical=canonical)
        if n is None:
            label = "canonical specified part" if canonical else "specified part"
            print(f"No odd perfect completion with {label} S={prefix} by coprime distinct prime squares.")
        else:
            print(f"Odd perfect completion N={n}, U={n//prefix}.")


if __name__ == "__main__":
    main()
