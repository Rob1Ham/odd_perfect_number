"""Test the abundancy ceiling from two possible roles at primes up to 10^7.

A prime disappears if both its square role and its fifth-block supplier role
are impossible. Only vanished primes within the window propagate constraints.
Survivors are permitted by this relaxation. The calculation does not assert
that they occur simultaneously in a perfect number.
"""

from five_thirds_two_high_suppliers import prime_sieve


BOUND = 10**7
SCALE = 10**9


def mark_preimages(mask, prime, order):
    """Mark residues whose multiplicative order modulo prime is 3 or 5."""
    if (prime - 1) % order:
        return
    exponent = (prime - 1) // order
    base = 2
    root = pow(base, exponent, prime)
    while root == 1:
        base += 1
        root = pow(base, exponent, prime)
    residue = root
    for _ in range(order - 1):
        mask[residue::prime] = bytes([1]) * len(range(residue, len(mask), prime))
        residue = residue * root % prime


def main():
    is_prime = prime_sieve(BOUND + 1)
    primes = [q for q in range(7, BOUND + 1, 2) if is_prime[q]]
    square_impossible = bytearray(BOUND + 1)
    high_impossible = bytearray(BOUND + 1)
    processed = bytearray(BOUND + 1)
    for q in primes:
        high_impossible[q] = q <= 10000 or q % 15 != 1
    for q in (7, 11, 13, 61):
        square_impossible[q] = high_impossible[q] = 1
    while True:
        absent = [q for q in primes if square_impossible[q] and high_impossible[q] and not processed[q]]
        if not absent:
            break
        for q in absent:
            processed[q] = 1
            mark_preimages(square_impossible, q, 3)
            mark_preimages(high_impossible, q, 5)

    survivors = [q for q in primes if not square_impossible[q]]
    subtotal = 0
    for count, q in enumerate(survivors, 1):
        subtotal += SCALE // q
        # The product of the square indices is >= 1 + sum(1/q).
        if 121 * subtotal > 14 * SCALE:
            print(f"{len(survivors)} possible square bases remain through {BOUND}.")
            print(f"The first {count} end at {q}. Their reciprocal sum is at least {subtotal}/{SCALE}.")
            print("Their square-index product exceeds 135/121.")
            return
    raise ArithmeticError("The remaining bases did not exceed the required threshold")


if __name__ == "__main__":
    main()
