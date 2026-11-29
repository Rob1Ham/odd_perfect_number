"""Look for odd squares of a prescribed rational abundancy between one and two.

The size bound is on the square root. --compare checks the search against
direct divisor sums for every attained index in the same finite domain.
The program supplies candidates and regression controls for the Lean work.
"""

import argparse
from collections import defaultdict
from fractions import Fraction
from math import gcd, isqrt

from five_thirds_arithmetic import sigma_power


def least_factor_within(n, limit):
    """Return the least prime dividing odd n > 1 if it fits the limit."""
    for p in range(3, min(isqrt(n), limit) + 1, 2):
        if n % p == 0:
            return p
    return n if n <= limit else None


def find_witnesses(target, root_limit):
    """Return square roots and ordered prime powers along their search paths."""
    if not 1 < target < 2 or root_limit < 1:
        raise ValueError("Expected 1 < target < 2 and a positive root limit")
    stack = [(1, 1, ())]
    found = {}
    while stack:
        root, divisor_sum, path = stack.pop()
        residual = target * Fraction(root * root, divisor_sum)
        if residual == 1:
            found[root] = path
            continue
        b = residual.denominator
        room = root_limit // root
        if residual < 1 or b <= 1 or b > room * room or b % 2 == 0 or gcd(b, root) != 1:
            continue
        p = least_factor_within(b, room)
        if p is None:
            continue
        power, exponent = p, 2
        while power <= room:
            stack.append((root * power, divisor_sum * sigma_power(p, exponent),
                          path + ((p, exponent),)))
            power *= p
            exponent += 2
    return found


def direct_square_sum(root):
    """Sum paired divisors of root² without using a prime factorization."""
    n = root * root
    return root + sum(k + n // k for k in range(1, root) if n % k == 0)


def compare_all(root_limit):
    expected = defaultdict(set)
    for root in range(1, root_limit + 1, 2):
        index = Fraction(direct_square_sum(root), root * root)
        if 1 < index < 2:
            expected[index].add(root)
    for index, roots in expected.items():
        actual = set(find_witnesses(index, root_limit))
        if actual != roots:
            raise ArithmeticError(f"{index}: recovered {actual}, expected {roots}")
    target = Fraction(5, 3)
    if set(find_witnesses(target, root_limit)) != expected.get(target, set()):
        raise ArithmeticError("Five-thirds search disagrees with divisor sums")
    control = Fraction(97, 61)
    if root_limit >= 2379:
        path = find_witnesses(control, root_limit).get(2379)
        if path != ((61, 2), (3, 2), (13, 2)):
            raise ArithmeticError(f"Lost out-of-order prime selection: {path}")
    print(f"Matched {len(expected)} indices and {sum(map(len, expected.values()))} "
          f"roots against independent divisor sums.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root-limit", type=int, default=9999)
    parser.add_argument("--index", type=Fraction, default=Fraction(5, 3))
    parser.add_argument("--compare", action="store_true")
    args = parser.parse_args()
    witnesses = find_witnesses(args.index, args.root_limit)
    for root, path in sorted(witnesses.items()):
        print(f"d={root * root}, root={root}, prime powers in search order={path}")
    print(f"{len(witnesses)} witnesses for {args.index}, odd square roots ≤ {args.root_limit}.")
    if args.compare:
        compare_all(args.root_limit)


if __name__ == "__main__":
    main()
