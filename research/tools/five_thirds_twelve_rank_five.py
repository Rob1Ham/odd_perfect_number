"""Exclude a two-residue 5/3 witness with 41, 47 and at most twelve primes in 5d.

The preceding five_thirds_twelve_pairs replay gives 544 possible pairs x,y
and four other cofactor primes above 10^8, all 2 modulo 3. This final stage
reconstructs the pairs and tests the five component sources 41,47,61,x,y.
Use --with-prerequisites to run the preceding stages too. Requires python-flint
and a C++17 compiler. All intermediate files are temporary.

Each actual exponent length has a prime divisor ell >= 5. After removing
the permitted small prime divisors of Phi_ell(p), the residual is supported
on the four primes above 10^8. Quadratic characters turn products into XOR.
Residuals equal to 1 modulo 3 have even total multiplicity on those four
primes, giving a subspace of dimension at most three. Four independent even
rows from 41,47,x,y are therefore impossible. In every other case, fix an
odd row from one of those sources. A relation among all five rows would
give XOR zero or the fixed row as a subset sum of the other four. The
checker excludes both possibilities, which would require dimension five.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from math import prod
from pathlib import Path
from subprocess import PIPE, Popen, run
from tempfile import TemporaryDirectory

from flint import fmpz

from five_thirds_twelve_characters import character_moduli, verify_least_prime_bound
from five_thirds_twelve_fixed import prime_flags
from five_thirds_twelve_pairs import CUTOFF, FIXED, component_cap, possible_pairs, verify_pairs


SCREEN = 10**6  # exceeds both x and y in every remaining pair
LARGE = 10**8
KNOWN = {5, 13, *FIXED}
ROW_COUNT = 574_913
ROW_SHA256 = '9c758ab288cc27d994c6de6fdbeb12a44cfc6b1eb3200679e06cdbfd6dad2a0e'
CASE_COUNTS = {
    # Number of pairs with a fixed odd choice, such choices, and exact XOR lookups.
    'even': (0, 0, 927_909_636),
    '41': (12, 12, 42_854_572),
    '47': (7, 7, 25_450_452),
    'x': (2, 2, 13_233_983),
    'y': (137, 146, 832_186_732),
}


def bounded_pairs():
    flags = prime_flags(CUTOFF)
    primes = [p for p in range(5, CUTOFF, 6) if flags[p]]
    candidates = [p for p in primes if 1277 <= p <= 3824]
    pairs = possible_pairs(candidates, primes, [LARGE] * 4, fixed_exponent=10)
    assert len(pairs) == 544 and pairs == sorted(set(pairs))
    assert max(y for _, y in pairs) < SCREEN
    return pairs


def reduced_residue(base, length, factors, modulus):
    """Compute the stripped cyclotomic factor modulo the character modulus."""
    strip = 1
    for q in factors:
        power = q
        if (base - 1) % q:
            assert pow(base, length, q) == 1
            while pow(base, length, power * q) == 1:
                power *= q
        else:
            # For prime length, LTE gives exactly one copy in this case.
            assert q == length
        strip *= power

    # Computing the numerator modulo divisor*modulus permits exact division,
    # even if some of the stripped primes divide the character modulus.
    divisor = (base - 1) * strip
    numerator = pow(fmpz(base), length, divisor * modulus) - 1
    assert numerator % divisor == 0
    return int(numerator // divisor)


def direct_residue(base, length, factors, modulus):
    value = (fmpz(base)**length - 1) // (base - 1)
    for q in factors:
        assert value % q == 0
        while value % q == 0:
            value //= q
    assert value > 1
    return int(value % modulus)


def quadratic_signature(residue, characters):
    vector = 0
    for q, squares in characters:
        value = residue % q
        assert value
        vector = 2 * vector + (value not in squares)
    assert vector, 'A nonempty zero vector requires separate treatment.'
    # The first of the 128 characters is the quadratic character modulo 3.
    assert vector >> 127 == (residue % 3 == 2)
    return vector


def write_rows(path, pairs, scanner, direct):
    associations = defaultdict(list)
    for x, y in pairs:
        for base in (*FIXED, x, y):
            associations[base].append((x, y))
    # Five known bases among nine allow 2*9-5=13 remaining opening/closing
    # labels in the height argument. 18*p^(2e) <= 1170*v for each component.
    max_x = max(x for x, _ in pairs)
    max_y = max(y for _, y in pairs)
    height = fmpz(1170 * prod(FIXED) * max_x * max_y)**8192
    flags = prime_flags(SCREEN)
    characters = character_moduli(flags, count=128)
    modulus = fmpz(prod(q for q, _ in characters))
    # Caps decrease with the base. Many consecutive y values have the same
    # cap; one exact lower comparison then suffices to reuse it.
    caps = {}
    cap = None
    for p in sorted(associations):
        if cap is None or 18 * fmpz(p)**(2 * (cap - 1)) > height:
            cap = component_cap(height, p)
        caps[p] = cap
    assert len(caps) == 569
    command = [str(scanner), str(SCREEN)]
    for p, cap in caps.items():
        command.extend(map(str, (p, cap, 1277)))

    counts = Counter()
    direct_count = 0
    odd_pairs = defaultdict(set)
    odd_choices = Counter()
    previous = (0, 0)
    with path.open('w') as stream, Popen(command, stdout=PIPE, text=True) as process:
        stream.write(f'{ROW_COUNT}\n')
        for line in process.stdout:
            p, ell, *factors = map(int, line.split())
            assert (p, ell) > previous and 5 <= ell <= caps[p] and flags[ell]
            previous = (p, ell)
            assert factors == sorted(set(factors))
            assert all(2 <= q <= SCREEN and flags[q] for q in factors)
            outside = [q for q in factors if q not in KNOWN]
            if len(outside) > 2:
                continue
            # Rows without extra factors apply to every pair containing p.
            if outside and not any(all(q in pair for q in outside) for pair in associations[p]):
                continue

            residue = reduced_residue(p, ell, factors, modulus)
            vector = quadratic_signature(residue, characters)
            odd = residue % 3 == 2
            # Direct full integers independently check every ordinary odd
            # row and at least the first accepted row of every source base.
            if direct or not counts[p] or (p != 61 and odd):
                assert residue == direct_residue(p, ell, factors, modulus)
                direct_count += 1
            counts[p] += 1
            high, low = divmod(vector, 1 << 64)
            first, second = (outside + [0, 0])[:2]
            stream.write(f'{p} {ell} {high} {low} {first} {second}\n')
            if odd and p != 61:
                for x, y in associations[p]:
                    if all(q in (x, y) for q in outside):
                        role = str(p) if p in FIXED else ('x' if p == x else 'y')
                        odd_pairs[role].add((x, y))
                        odd_choices[role] += 1
        assert process.wait() == 0
    assert sha256(path.read_bytes()).hexdigest() == ROW_SHA256
    assert set(counts) == set(caps) and sum(counts.values()) == ROW_COUNT
    assert sum(counts[y] for y in {y for _, y in pairs}) == 528_689
    assert {key: (len(odd_pairs[key]), count) for key, count in odd_choices.items()} == {
        key: count[:2] for key, count in CASE_COUNTS.items() if key != 'even'
    }
    assert len(set().union(*odd_pairs.values())) == 153
    print(f'{ROW_COUNT} rows at {len(caps)} bases. Direct full-integer checks: {direct_count}. '
          '391 pairs have only even ordinary rows.', flush=True)


def check_controls(binary, work):
    """An odd fifth vector depends on four independent vectors; an empty row is invalid."""
    pairs = work / 'control-pairs'
    rows = work / 'control-rows'
    pairs.write_text('1\n1277 528041\n')
    odd = 1 << 63
    initial = f'5\n41 17 0 2 0 0\n47 19 0 4 0 0\n61 23 {odd} 1 0 0\n1277 29 0 8 0 0\n'
    rows.write_text(initial + f'528041 31 {odd} 16 0 0\n')
    run([binary, pairs, rows], check=True, capture_output=True)
    rows.write_text(initial + f'528041 31 {odd} 15 0 0\n')
    dependent = run([binary, pairs, rows], capture_output=True, text=True)
    assert dependent.returncode == 1 and 'case y' in dependent.stderr
    rows.write_text(initial + '528041 31 0 0 0 0\n')
    invalid = run([binary, pairs, rows], capture_output=True, text=True)
    assert invalid.returncode == 2 and 'zero vector' in invalid.stderr


def verify_rank_five(with_prerequisites=False, direct=False):
    pairs = bounded_pairs()
    if with_prerequisites:
        verify_least_prime_bound()
        assert verify_pairs() == pairs
    with TemporaryDirectory() as directory:
        work = Path(directory)
        scanner = work / 'component_factors'
        binary = work / 'five_character_pairs'
        for source, output in [('five_thirds_component_factors.cpp', scanner),
                               ('five_thirds_five_character_pairs.cpp', binary)]:
            run(['c++', '-O3', '-std=c++17', '-Wall', '-Wextra', '-Werror',
                 Path(__file__).with_name(source), '-o', output], check=True)
        check_controls(binary, work)
        pair_file = work / 'pairs'
        row_file = work / 'rows'
        pair_file.write_text(f'{len(pairs)}\n' + ''.join(f'{x} {y}\n' for x, y in pairs))
        write_rows(row_file, pairs, scanner, direct)
        completed = {}
        with Popen([binary, pair_file, row_file], stdout=PIPE, text=True) as process:
            for line in process.stdout:
                case, num_pairs, num_odd, probes = line.split()
                stats = tuple(map(int, (num_pairs, num_odd, probes)))
                assert case not in completed and stats == CASE_COUNTS[case]
                completed[case] = stats
                print(f'Case {case}: {stats[2]} exact lookups, no dependence.', flush=True)
            assert process.wait() == 0
        assert completed == CASE_COUNTS
    print('All 544 pairs excluded. A two-residue witness with 41 and 47 requires '
          'at least thirteen distinct primes in 5d.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--with-prerequisites', action='store_true',
                        help='first rerun the least-prime and 544-pair bounds')
    parser.add_argument('--direct', action='store_true',
                        help='also reconstruct every full cyclotomic integer')
    args = parser.parse_args()
    if not __debug__:
        parser.error('Run ordinary Python with assertions enabled.')
    verify_rank_five(args.with_prerequisites, args.direct)
