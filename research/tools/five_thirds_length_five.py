"""Bound every multiple of five in the eleven-prime two-residue family.

The geometric sum at 61 forces 131 and 21491 into the cofactor. In
addition 61 and a distinct supplier greater than 10**32 occupy two
positions. Enumerate zero to four remaining components. Each rational
interval covers an exact exponent or an unbounded tail of exponents.
"""

from five_thirds_length191 import SUPPLIER_BOUND, check_four_remaining
from five_thirds_three_large import component_intervals, index, limit, prime


def check_supports():
    assert prime(131) and prime(21491)
    assert (61**5-1)//60 == 5*131*21491
    counts = [0]*5
    for low_a, high_a in component_intervals(131):
        for low_b, high_b in component_intervals(21491):
            low = index(61, 190)*low_a*low_b
            high = limit(61)*high_a*high_b*limit(SUPPLIER_BOUND)
            row = check_four_remaining(low, high, {131, 21491})
            counts = [before+extra for before, extra in zip(counts, row)]
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run ordinary Python to retain the arithmetic checks.")
    print("No surviving intervals. States for 0 through 4 remaining slots:", check_supports())
