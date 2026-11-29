"""Reconstruct a product of distinct prime squares with a given deficient index.

Use --index A/B for a rational abundancy or --prefix S for an odd perfect
completion S*U with gcd(S,U)=1. --canonical additionally requires every
component already in S to have exponent different from two. No size bound
on U or on its primes is an input.
Trial division can be expensive on large arguments.
"""

import argparse
from fractions import Fraction
from math import gcd, isqrt, prod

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


def check():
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
    print("Checked 10,000 odd specified parts through 20,001; the parity-unrestricted output was 7·4=28.")
    print(f"Verified {checked} attained indices by direct divisor sums, both forced-order controls, the repeated-prime rejection, and 7·2²=28.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--index", type=Fraction, metavar="A/B")
    mode.add_argument("--prefix", type=int, metavar="S")
    mode.add_argument("--canonical", type=int, metavar="S")
    mode.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    elif args.index is not None:
        if not 0 < args.index < 2:
            parser.error("--index must be positive and less than two")
        path = square_completion(args.index)
        if path is None:
            print(f"No product of distinct prime squares has index {args.index}.")
        else:
            print(f"U={prod(path)**2}, square bases in selection order={path}")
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
