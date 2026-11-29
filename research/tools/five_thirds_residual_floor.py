"""Verify a one-billion lower bound on residual prime factors at 26 lengths.

For each prime length n, remove every copy of the two listed prime factors
from (61**n - 1)//60. Call the remaining positive integer R. The gcd with
60 excludes prime factors p for which 61 is one modulo p. Every prime p
dividing R therefore gives 61 multiplicative order n modulo p. As n is odd
and p is an odd prime, p is 1 modulo 2*n. The product below includes every
such integer through the cutoff, even composites. A gcd of one therefore
certifies the lower bound independently of any sieve or residue hypothesis.
"""

from argparse import ArgumentParser
from math import gcd, isqrt, prod


ROWS = (
    (251, 503, 520073),
    (431, 863, 538751),
    (521, 138587, 563723),
    (683, 1367, 1447961),
    (1013, 2027, 544463189),
    (1259, 14015189, 47902433),
    (1583, 3167, 31365563),
    (1601, 12809, 493109),
    (1811, 138523391, 498698693),
    (2819, 5639, 6348389),
    (2927, 6977969, 7785821),
    (3761, 7523, 30089),
    (5039, 10079, 3335819),
    (5273, 522955049, 728412221),
    (5309, 169889, 38171711),
    (5441, 10883, 3961049),
    (6173, 12347, 8901467),
    (6287, 88019, 504770657),
    (6299, 768479, 1410977),
    (6473, 673193, 28053983),
    (6827, 289451147, 486191633),
    (8273, 16547, 711479),
    (8297, 66377, 215723),
    (8663, 17327, 121283),
    (9929, 1092191, 10921901),
    (10799, 21599, 27883019),
)


def prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % p for p in range(3, isqrt(n) + 1, 2))


def progression_product(step, first, stop, modulus):
    """Product of 1 + step*k over first <= k < stop, reduced modulo modulus."""
    if stop - first <= 64:
        return prod(range(1 + step*first, 1 + step*stop, step)) % modulus
    middle = (first + stop) // 2
    left = progression_product(step, first, middle, modulus)
    right = progression_product(step, middle, stop, modulus)
    return left * right % modulus


def verify(n, a, b, cutoff):
    if not (prime(n) and 65 < n and a < b and prime(a) and prime(b)):
        raise ValueError(f"Invalid prime length or input factors in row {n, a, b}")
    residual = (61**n - 1) // 60
    for q in (a, b):
        if residual % q:
            raise ValueError(f"{q} does not divide the output at length {n}")
        while residual % q == 0:
            residual //= q
    if residual <= 1 or gcd(residual, 60) != 1:
        raise ValueError(f"Unexpected residual at length {n}")
    step = 2*n
    count = (cutoff - 1) // step
    divisor = gcd(residual, progression_product(step, 1, count+1, residual))
    if divisor != 1:
        raise ValueError(f"Length {n} has a residual common divisor {divisor}")
    return count


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--bound', type=int, default=10**9,
                        help='Inclusive upper bound on the potential prime divisor')
    parser.add_argument('--length', type=int, choices=[r[0] for r in ROWS],
                        help='Check a single listed length')
    args = parser.parse_args()
    if args.bound < 1:
        parser.error('--bound must be positive')
    rows = [r for r in ROWS if args.length is None or r[0] == args.length]
    total = 0
    for n, a, b in rows:
        count = verify(n, a, b, args.bound)
        total += count
        print(f'{n}: {count:,} progression terms, residual gcd 1', flush=True)
    print(f'Verified {len(rows)} lengths at cutoff {args.bound:,} using {total:,} terms.')


if __name__ == '__main__':
    main()
