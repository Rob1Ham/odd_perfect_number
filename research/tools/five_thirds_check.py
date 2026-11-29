"""Replay the two finite divisor-sum equations and the first return tests.

With a directory argument, also recompute the bounds from Cremona's four
allcurves files. Without it, use the recorded catalogue bounds.
"""

import argparse
from fractions import Fraction
from hashlib import sha256
from math import isqrt, prod
from pathlib import Path

from five_thirds_arithmetic import abundancy, prime_by_trial_division, sigma_power


# Conductor multiple -> (number of curves, largest minimal c4).
CATALOGUE = {5616: (328, 3264303888), 38064: (318, 2682589456)}
FILE_HASHES = {
    "00000-09999": "259f3846329395b371e8079c77a6f1097adaebc98a054974573e241416efa968",
    "10000-19999": "8cb6f95c0a42e8ae575350e761b80870a64d3b9bb3bab698341b03b4b0cac1db",
    "20000-29999": "3a2863d2b9a9f7e422dd237d265f203c6bfe4b0a9bfb61610248b31447a86378",
    "30000-39999": "693409b3d8099268df7c454cc33ba690dfd2eab4fb06c3a4326b6b8234d7fc6e",
}


def verify_catalogue(directory):
    rows = {multiple: [] for multiple in CATALOGUE}
    for suffix, digest in FILE_HASHES.items():
        path = directory / f"allcurves.{suffix}"
        data = path.read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected contents of {path}")
        for line in data.splitlines():
            conductor, _, _, coefficients, _, _ = line.split()
            for multiple, values in rows.items():
                if multiple % int(conductor) == 0:
                    a1, a2, a3, a4, _ = map(int, coefficients[1:-1].split(b","))
                    b2 = a1**2 + 4*a2
                    b4 = 2*a4 + a1*a3
                    values.append(b2**2 - 24*b4)
    assert {m: (len(v), max(v)) for m, v in rows.items()} == CATALOGUE
    print("Verified the file hashes, row counts and both maximal c4 values.")


def check_roots(multiplier, base, conductor_multiple, expected):
    """List all nonnegative x with x^2+x+1 = multiplier * base^j."""
    max_c4 = CATALOGUE[conductor_multiple][1]
    z = multiplier
    exponent = 0
    hits = []
    while 16*(z-3) <= max_c4:
        root = isqrt(4*z-3)
        if root**2 == 4*z-3:
            x = (root-1)//2
            assert x*x+x+1 == z
            hits.append((exponent, x))
        exponent += 1
        z *= base
    assert hits == expected
    print(f"G(x) = {multiplier} * {base}^j: (j, x) = {hits}")


def check_factor_relations():
    assert 3*abundancy(3, 2)*abundancy(5, 2) > 5
    assert 3*abundancy(3, 2)*abundancy(7, 2) > 5
    assert sigma_power(3, 2) == 13 and sigma_power(13, 2) == 3*61
    assert 3*abundancy(3, 2)*abundancy(13, 2)*65 == 5*61
    assert pow(13, 3, 61) == 1 and 13 % 61 != 1
    assert sigma_power(61, 4) == 5*131*21491
    assert all(prime_by_trial_division(p) for p in (13, 61, 79, 131, 21491))
    assert 131 % 13 == 1 and sigma_power(131, 12) % 79 == 0
    assert 21491 % 13 != 1
    assert 131 % 61 != 1 and pow(131, 5, 61) == 1
    assert pow(21491, 5, 61) != 1
    assert 131 % 5 == 21491 % 5 == 1
    for length, forbidden_prime in ((11, 199), (17, 103)):
        assert prime_by_trial_division(forbidden_prime) and forbidden_prime % 3 == 1
        assert sigma_power(61, length-1) % forbidden_prime == 0
    factors = (3297113, 11681692691969)
    assert sigma_power(53, 12) == 13*factors[0]*factors[1]
    assert all(prime_by_trial_division(p) and p % 39 == 14 for p in factors)
    print("Verified the forced factors and the exclusions of 131 and 21491 as suppliers.")


def check_tabulated_length_divisors():
    """Brent's factors.gz (2011-09-16), selected minus rows at six bases."""
    witnesses = {
        29: [(23, 131327761273), (37, 24603599107), (61, 13751019673)],
        41: [(19, 87423871753)],
        47: [(23, 6630274723), (43, 5595019993), (73, 3789560233), (89, 5110696663)],
        131: [(17, 291092780479), (29, 526164866263), (37, 41743452763)],
        251: [(19, 165568099843), (71, 6162150493)],
        257: [(79, 16259314849)],
    }
    for base, rows in witnesses.items():
        for length, prime in rows:
            assert prime_by_trial_division(prime) and prime % 3 == 1 and prime not in (13, 61)
            assert sigma_power(base, length - 1) % prime == 0
    print("Verified fourteen tabulated prime divisors excluding multiples of the listed lengths.")


def check_residual_257():
    """Finite arithmetic for the fifteen-prime bound when 257 divides the cofactor."""
    target = Fraction(13 * 61**3, 131 * 21491)
    forbidden = {4: 11, 6: 160174771, 10: 23, 12: 1327, 16: 115057, 18: 1238383}
    assert set(forbidden) == {a for a in range(1, 22) if a % 6 in (0, 4)}
    for exponent, prime in forbidden.items():
        assert prime_by_trial_division(prime)
        assert sigma_power(257, exponent) % prime == 0
        assert prime in (11, 23) or (prime % 3 == 1 and prime not in (13, 61))

    # The fixed components exclude 11. Every prime of the square u is at least 29.
    assert prod(abundancy(p, e) for p, e in ((3, 2), (5, 1), (11, 2), (13, 2))) > 2
    assert abundancy(19, 2) > target
    assert abundancy(23, 2) * abundancy(131, 2) > target
    assert [p for p in range(20, 29) if prime_by_trial_division(p)] == [23]

    # Nielsen gives a <= t(t-1) with t primes 1 mod 257. Now a >= 22 forces t >= 6.
    assert 5 * 4 < 22
    fixed = (131, 257, 21491)
    assert all(p % 257 != 1 for p in (*fixed, 3, 5, 13, 61))
    assert [n for n in range(771) if n % 257 == 1 and n % 3 == 2] == [515]
    first_six = [p for p in range(515, 45234, 771) if prime_by_trial_division(p)]
    assert first_six == [9767, 17477, 26729, 34439, 43691, 45233]
    upper = prod(Fraction(p, p - 1) for p in (*fixed, *first_six, 29))
    assert upper < Fraction(1048092, 1000000) < target
    print("Verified the 257 divisor-sum witnesses and the strict bound for ten residual primes.")


def check_large_fermat_factor():
    """Exact abundance gaps when a Fermat prime at least 65537 divides u."""
    def limit(p):
        return Fraction(p, p - 1)

    target = Fraction(13 * 61**3, 131 * 21491)
    upper = limit(131) * limit(21491) * limit(65537)**4
    lower = abundancy(131, 4) * abundancy(21491, 4)
    assert upper * limit(29) < target
    assert upper * limit(53)**2 < target

    gaps = [(29, 239, 244), (41, 69, 70), (47, 56, 57)]
    assert [p for p in range(29, 53) if p % 6 == 5 and prime_by_trial_division(p)] == [
        a for a, _, _ in gaps
    ]
    for a, lo, hi in gaps:
        assert lower * abundancy(a, 4) * abundancy(lo, 4) > target
        assert upper * limit(a) * limit(hi) < target
        assert all(n % 6 != 5 for n in range(lo + 1, hi))
    print("Verified all three prime gaps for a residual Fermat prime at least 65537.")


def check_prior_art_examples():
    # The published 61^52 factorization and the two congruence requirements.
    large, remainder = divmod(sigma_power(61, 52), 107 * 2333)
    assert remainder == 0 and len(str(large)) == 88
    known = (3, 5, 13, 61, 107, 2333, large)
    assert all(p % 30 != 11 and p % 39 != 14 for p in known)
    assert [p for p in known if p > 10000] == [large]
    assert [n for n in range(390) if n % 30 == 11 and n % 39 == 14] == [131]
    assert [n for n in range(1381, 1452) if n % 30 == 11 and prime_by_trial_division(n)] == [1451]

    # Cohen's residual abundancy, and the two residue tests for the Mordell reduction.
    assert 13 * 61**3 == 2950753 and 131 * 21491 == 2815321
    for modulus, expected in ((7, {0, 2, 3}), (97, {0, 1, 3, 4})):
        assert pow(61, 6, modulus) == 1
        squares = {a*a % modulus for a in range(modulus)}
        allowed = {j for j in range(6) if (52*61**j-3) % modulus in squares}
        assert allowed == expected
    assert 52**3 - 8112 == 364**2
    assert (-7) % 31 not in {a*a % 31 for a in range(31)}

    # Check the published factor chain and the counterexample to the s=3 proof step.
    assert sigma_power(21491, 2) == 421 * 1097113
    assert all(prime_by_trial_division(p) and p % 3 == 1 for p in (421, 1097113))
    assert 21491 % 7 == 1
    triperfect = 2**9 * 3 * 11 * 31
    assert triperfect == 523776 and sigma_power(2, 9) * 4 * 12 * 32 == 3 * triperfect

    # Compute the divisor sum modulo the next prime power without building r^length.
    r = 12689
    length = 13 * 61**3
    assert prime_by_trial_division(r) and r % 3 == 2 and (length-1) % 6 == 0
    for prime, exponent in ((13, 1), (61, 3)):
        modulus = (r-1) * prime**(exponent+1)
        residue = (pow(r, length, modulus)-1) // (r-1)
        assert residue % prime**exponent == 0 and residue != 0
    assert prime_by_trial_division(6397) and 6397 % 3 == 1
    assert sigma_power(r, 12) % 6397 == 0
    print("Verified the prior-art comparisons and the shared-supplier example.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python so the arithmetic assertions run.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalogue_dir", nargs="?", type=Path)
    args = parser.parse_args()
    if args.catalogue_dir is not None:
        verify_catalogue(args.catalogue_dir)
    check_roots(3, 13, 5616, [(0, 1), (2, 22)])
    check_roots(1, 61, 38064, [(0, 0)])
    check_roots(13, 61, 38064, [(0, 3)])
    check_factor_relations()
    check_tabulated_length_divisors()
    check_prior_art_examples()
    check_residual_257()
    check_large_fermat_factor()
