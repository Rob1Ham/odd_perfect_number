"""Generate grid-cut witnesses for the recurring fourth-prime interval.

Run with an output directory. The first 25 rows reproduce the original grid
certificates. For the other 156 rows the generator proposes a stricter lower
bound on y. The Lean proof must verify that bound, the corresponding rational
parameters, cofactor coverage, and both integer inequalities at every cut.
"""

import argparse
from bisect import bisect_left, bisect_right
from fractions import Fraction
from functools import lru_cache
from math import ceil, floor
from pathlib import Path

from five_thirds_arithmetic import prime_by_trial_division
from five_thirds_exploratory_quartic import limiting_index, quartic, smooth_products

LOW_X, END_X = 5_000_000_000, 25_000_000_000
TOP = limiting_index(10**85)
# The fixed target divided by the five known limiting prime indices.
FIXED_RATIO = Fraction(13 * 61**3, 131 * 21491)
for fixed_prime in (131, 21491, 29, 251, 5231):
    FIXED_RATIO /= limiting_index(fixed_prime)


def parameters(u):
    ratio = FIXED_RATIO / limiting_index(u)
    low = max(LOW_X, floor(ratio / (ratio - 1)) + 1)
    low += (5 - low) % 6
    bound = limiting_index(low) * TOP
    ymax = min(10**24, ceil(ratio / (ratio - bound))) if bound < ratio else 10**24
    high = min(END_X - 1, ymax)
    correction = (1 - Fraction(1, 10**64)) * (1 - Fraction(1, u**11))
    lower = correction * (1 - Fraction(1, low**5)) / ratio
    upper = TOP / ratio
    error = (min(END_X, ymax) * ymax * (TOP - correction)
             + Fraction(ymax, low**4) + Fraction(1, low**3))
    gap = ratio.denominator * limiting_index(low)**2 * error < 3
    return lower, upper, low, high, ymax, gap


def grid_offsets(u, lower, upper, low, high, ymax, fixed, min_y):
    last = (high - low) // 6

    @lru_cache(maxsize=65536)
    def right(j):
        x = low + 6*j
        value = quartic(x)
        n = upper.denominator * x**4
        den = n - upper.numerator * value
        y = ymax if den <= 0 else min(ymax, n // den)
        return value, y - (y - 11) % 30

    @lru_cache(maxsize=65536)
    def left(j):
        x = low + 6*j
        value = quartic(x)
        n = lower.denominator * x**4
        den = n - lower.numerator * value
        if den <= 0:
            return value, None
        y = (n + den - 1) // den
        return value, y + (11 - y) % 30

    def candidate(m, k):
        value, y = right(0)
        if value > m*y**k:
            return 0
        value, y = left(last)
        if y is None or value < m*y**k:
            return last + 1
        a, b = 0, last + 1
        while a + 1 < b:
            j = (a + b) // 2
            value, y = right(j)
            if value <= m*y**k:
                a = j
            else:
                b = j
        value, y = left(a)
        if y is not None and value >= m*y**k:
            raise ValueError(f'No cut for u={u}, k={k}, M={m}')
        return a + 1

    offsets = []
    for k in range(1, 4):
        row = []
        cap = quartic(high) // min_y**k
        minimum = (quartic(low) + ymax**k - 1) // ymax**k
        for e in range(8 if u % 5 == 1 else 1):
            power = u**e
            start = bisect_left(fixed, (minimum + power - 1) // power)
            stop = bisect_right(fixed, cap // power)
            for base in fixed[start:stop]:
                m = base*power
                if m % 3 == 2**k % 3:
                    row.append(candidate(m, k))
        offsets.append(row)
    return offsets


def lean_array(offsets):
    words = []
    for i in range(0, len(offsets), 16):
        block = offsets[i:i + 16]
        if any(n < 0 or n >= 2**32 for n in block):
            raise ValueError('Grid offset does not fit the word format')
        words.append(hex(sum(n << (32*j) for j, n in enumerate(block))))
    return '#[\n    ' + ',\n    '.join(words) + ']'


HEADER = """module

public import OddPerfect.FiveThirdsQuarticWitness

/-!
# Grid certificates for the recurring quartic component

The packed integers give the position of the cut for each cofactor in the
public enumeration. The verification theorem checks the original inequalities.
-/

public section
namespace OddPerfect.FiveThirds.QuarticCertificates
"""


def tightened_bounds(u, low, high):
    ratio = FIXED_RATIO / limiting_index(u)
    correction = (1 - Fraction(1, 10**64)) * (1 - Fraction(1, u**11))
    scale = ratio.denominator * limiting_index(low)**2
    margin = Fraction(3, 1)/scale - Fraction(1, low**3)
    slope = END_X * (TOP-correction) + Fraction(1, low**4)
    threshold = max(0, floor(margin / slope) - 1)
    error = (min(END_X, threshold) * threshold * (TOP-correction)
             + Fraction(threshold, low**4) + Fraction(1, low**3))
    if scale*error >= 3:
        raise ValueError(f'Unconfirmed gap threshold for u={u}')
    min_y = max(low+1, threshold+1)
    q = limiting_index(min_y) * TOP
    if q < ratio:
        high = min(high, ceil(ratio/(ratio-q)))
    return threshold, min_y, high


def lean_witness(u, fixed, tight):
    c, d, low, high, ymax, gap = parameters(u)
    if gap:
        return None
    min_y = low + 1
    if tight:
        threshold, min_y, high = tightened_bounds(u, low, high)
    args = ', '.join(map(str, (c.numerator, c.denominator, d.numerator,
                               d.denominator, low, high, ymax)))
    if high < low:
        offsets = [[], [], []]
    else:
        offsets = grid_offsets(u, c, d, low, high, ymax, fixed, min_y)
    arrays = ',\n  '.join(lean_array(row) for row in offsets)
    row = f'⟨{u}, ⟨{args}⟩, #[{arrays}]⟩'
    if tight:
        row = f'⟨{row}, {threshold}⟩'
    kind = 'TightQuarticWitness' if tight else 'QuarticWitness'
    return (f'\n@[expose] def row{u} : {kind} :=\n  {row}\n'
            '\nset_option maxRecDepth 100000 in\nset_option maxHeartbeats 20000000 in\n'
            f'theorem row{u}_checked : row{u}.check = true := by decide +kernel\n')


def emit_file(folder, label, rows, tight=False):
    names = [f'row{u}' for u, _ in rows]
    body = ''.join(s for _, s in rows)
    kind = 'TightQuarticWitness' if tight else 'QuarticWitness'
    header = HEADER.replace('OddPerfect.FiveThirdsQuarticWitness', 'OddPerfect.FiveThirdsQuarticTightCompute') if tight else HEADER
    if label != 'First':
        group = label[0].lower() + label[1:]
        body += f'\n@[expose] def {group} : List {kind} := [{", ".join(names)}]\n'
        lemmas = ','.join(name + '_checked' for name in names)
        body += (f'\ntheorem {group}_checked : {group}.all {kind}.check = true := by\n'
                 f'  simp only [{group},List.all_cons,List.all_nil,{lemmas},Bool.true_and]\n')
    (folder / (label + '.lean')).write_text(header + ('\nset_option Elab.async false\n' if label != 'First' else '') + body +
        '\nend OddPerfect.FiveThirds.QuarticCertificates\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    args.directory.mkdir(parents=True, exist_ok=True)
    fixed = smooth_products()
    survivors = [u for u in range(5794133, 5806243, 6)
                 if prime_by_trial_division(u) and not parameters(u)[-1]]
    if len(survivors) != 181:
        raise ValueError(f'Unexpected number of quartic rows: {len(survivors)}')
    u = survivors[0]
    emit_file(args.directory, 'First', [(u, lean_witness(u, fixed, False))])
    for i in range(1, len(survivors), 12):
        group = (i-1)//12 + 1
        tight = group > 2
        label = ('Tight' if tight else 'Batch') + f'{group:02}'
        rows = [(u, lean_witness(u, fixed, tight)) for u in survivors[i:i+12]]
        emit_file(args.directory, label, rows, tight)


if __name__ == '__main__':
    main()
