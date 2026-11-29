"""Replay the proof's 10,000 cutoff, small-square catalogue, and exact index gaps."""

import argparse
from fractions import Fraction
from math import prod

from five_thirds_arithmetic import sigma_power
from square_completion import factorization


TARGET = Fraction(2950753, 2815321)
TAIL_LIMIT = Fraction(1000, 997)
NAMED = {13, 61, 17293}


def index(p, e):
    return Fraction(sigma_power(p, e), p**e)


def limit(p):
    return Fraction(p, p-1)


def small_rows():
    rows = []
    for x in range(29, 10001, 6):
        if x == 131 or factorization(x) != {x: 1}:
            continue
        outside = factorization(x*x+x+1).keys() - NAMED
        if not outside:
            raise ArithmeticError(f"The external prime is missing at x={x}")
        if len(outside) == 1:
            rows.append((next(iter(outside)), x))
    return sorted(rows)


def replay(rows):
    if len(rows) != len({h for h, x in rows}):
        raise ArithmeticError("A possible high prime has two small sources")
    # Four squares can supply 13 or 61. A further 24 have c < 8 and d < 3.
    # The two unbounded strips are dominated by convergent geometric series.
    error = Fraction(28, 10000) + 2*Fraction(5, 4)*Fraction(130, 129)*(
        Fraction(1, 5**8) + Fraction(1, 130**3))
    if error >= Fraction(3, 1000):
        raise ArithmeticError("The unexamined tail exceeds the proof's bound")
    blank = prod(limit(p) for p in (131, 21491, 17293, 29))*TAIL_LIMIT
    if blank >= TARGET:
        raise ArithmeticError("The residual index could be attained without a small square")
    above = []
    below = []
    for h, x in rows:
        lo = index(131, 2)*index(21491, 4)*index(h, 4)*index(x, 2)
        hi = prod(limit(p) for p in (131, 21491, 17293, h))*index(x, 2)*TAIL_LIMIT
        if lo > TARGET:
            above.append((h, x))
        elif hi < TARGET:
            below.append((hi, h, x))
        else:
            raise ArithmeticError(f"Unexcluded h={h}, x={x}, interval [{lo}, {hi}]")
    if len(rows) != 149 or set(above) != {(19, 2819), (37, 47), (67, 29)}:
        raise ArithmeticError("Unexpected catalogue or classification")
    hi, h, x = max(below)
    print(f"{len(rows)} distinct rows; {len(above)} above target and {len(below)} below.")
    print(f"The largest of the lower-side upper bounds occurs at (h,x)=({h},{x}): {hi}.")
    print(f"Upper bound without a small free square: {blank}. Required index: {TARGET}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-rows", action="store_true",
                        help="print the Lean list entries in ascending order of the high prime")
    args = parser.parse_args()
    rows = small_rows()
    if args.lean_rows:
        print(",\n".join("  " + ", ".join(f"({h},{x})" for h, x in rows[start:start+6])
                          for start in range(0, len(rows), 6)))
    else:
        replay(rows)


if __name__ == "__main__":
    main()
