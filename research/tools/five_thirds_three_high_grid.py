"""Replay the proof's 10,000 cutoff, small-square catalogue, and exact index gaps."""

import argparse
from fractions import Fraction
from itertools import product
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


def small_rows(named=NAMED):
    rows = []
    for x in range(29, 10001, 6):
        if x == 131 or factorization(x) != {x: 1}:
            continue
        outside = factorization(x*x+x+1).keys() - named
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


def geometric_error(scales):
    """Bound the reciprocal sum of all large square bases, with one exception."""
    ranges = []
    for scale in scales:
        count = 0
        while scale**count <= 10000:
            count += 1
        ranges.append(range(count))
    central = []
    for exponents in product(*ranges):
        size = prod(scale**exponent for scale, exponent in zip(scales, exponents))
        if size <= 10000:
            central.append(size)
    # Each central tuple costs at most 1/10000, as does the single 13 exception.
    mass = prod(limit(scale) for scale in scales)
    remainder = mass - sum(Fraction(1, size) for size in central)
    return Fraction(1 + len(central), 10000) + remainder


def variable_replay(rows):
    """Compare the complete range of residual indices when 131 and 21491 divide N."""
    if rows != small_rows(NAMED | {421, 1097113}):
        raise ArithmeticError("Adding the two possible high prime targets changed the catalogue")
    if len(rows) != len({h for h, x in rows}):
        raise ArithmeticError("A high prime admits more than one small square")
    minimum = 2 / (index(5, 1)*index(3, 2)*index(13, 2)*limit(61))
    maximum = 2 / (index(5, 1)*index(3, 2)*index(13, 2)*index(61, 4))
    high_error = geometric_error((5, 7, 130))
    named_error = geometric_error((7, 20, 130, 1000))
    if high_error >= Fraction(383, 100000) or named_error >= Fraction(1, 100):
        raise ArithmeticError("The unbounded geometric tail exceeded its allowance")
    high_tail = Fraction(100000, 99617)
    known = prod(limit(p) for p in (131, 21491, 17293))
    if known*limit(29)*high_tail >= minimum:
        raise ArithmeticError("The branch with 21491 high could reach the target without a small square")
    if known*limit(421)*limit(1097113)*Fraction(100, 99) >= minimum:
        raise ArithmeticError("The branch with 21491 squared could reach the target")
    above = below = 0
    for h, x in rows:
        lower = index(131, 2)*index(21491, 4)*index(h, 4)*index(x, 2)
        upper = known*limit(h)*index(x, 2)*high_tail
        if lower > maximum:
            above += 1
        elif upper < minimum:
            below += 1
        else:
            raise ArithmeticError(f"The target interval survives at h={h}, x={x}")
    print(f"Variable exponent at 61: residual target in ({minimum}, {maximum}].")
    print(f"Uniform reciprocal bounds: {high_error} with 21491 high, {named_error} with 21491 squared.")
    print(f"{above} catalogue pairs above the interval, {below} below.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-rows", action="store_true",
                        help="print the Lean list entries in ascending order of the high prime")
    parser.add_argument("--variable-61", action="store_true",
                        help="replay the full residual interval when 131 and 21491 divide N")
    args = parser.parse_args()
    rows = small_rows()
    if args.lean_rows:
        print(",\n".join("  " + ", ".join(f"({h},{x})" for h, x in rows[start:start+6])
                          for start in range(0, len(rows), 6)))
    elif args.variable_61:
        variable_replay(rows)
    else:
        replay(rows)


if __name__ == "__main__":
    main()
