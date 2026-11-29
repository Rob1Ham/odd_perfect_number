"""Exclude length 233 by the divisor sum of the compulsory component at 23.

The support generator covers the eleven-prime, two-residue branch. All its
remaining supports contain 23 to exponent at least 24. Beside the chosen
large supplier, every prime dividing sigma(23**e) divides 65, 61, the
geometric sum at 61, or an enumerated ordinary base. Stripping even the
union of those possible bases leaves a power of the supplier in a witness.
"""

from argparse import ArgumentParser
from math import gcd, isqrt

from five_thirds_length233 import check_length_233
from five_thirds_length233_large_output import check_bounded_supplier, check_length_233_large_output, check_prime_floor
from five_thirds_prime_outputs import primes_through


def order_at_base_23(q, trial_primes):
    """Compute the exact multiplicative order using the factorization of q−1."""
    order = unfactored = q-1
    for p in trial_primes:
        if p*p > unfactored:
            break
        if unfactored % p:
            continue
        while unfactored % p == 0:
            unfactored //= p
        while order % p == 0 and pow(23, order//p, q) == 1:
            order //= p
    if unfactored > 1 and pow(23, order//unfactored, q) == 1:
        order //= unfactored
    assert pow(23, order, q) == 1
    return order


def eligible_prime_orders(primes, last_length):
    trial = primes_through(isqrt(max(primes)))
    hits = []
    for q in sorted(primes):
        # The ordinary bases are certified prime by the support generator.
        assert q > 2 and 22 % q and q != 23
        order = order_at_base_23(q, trial)
        if order > last_length or gcd(order, 6) != 1:
            continue
        multiplicity = 1
        while pow(23, order, q**(multiplicity+1)) == 1:
            multiplicity += 1
        hits.append((q, order, multiplicity))
    return hits


def check_component_at_23(supports, *, length_at_61=233):
    """Each support supplies (prime, minimum allowed tail exponent) pairs."""
    primes = {5, 13, 61}
    for components in supports:
        assert any(p == 23 and e >= 24 for p, e in components)
        primes.update(p for p, _ in components)
    primes.remove(23)  # 23 never divides its own geometric sum.

    # Apply cofactor_height_from_chosen_primes with B={23,61}, C=61 and
    # 2*omega(v)-2 <= 14. In particular 23**e <= v < 23**80000.
    ceiling = 80_000
    assert (1040*23*61)**(2**14) < 23**ceiling
    hits = eligible_prime_orders(primes, ceiling)
    modulus = 61**8
    assert all(q != 61 for q, _, _ in hits)  # Thus every stripped factor is a unit.
    inverse_22 = pow(22, -1, modulus)
    output = (61**length_at_61-1)//60
    residue_output = pow(23, 25, output)
    residue_lift = pow(23, 25, modulus)
    tested = 0
    # L=e+1 is coprime to six and e is strictly below the ceiling.
    for length in range(25, ceiling+1):
        if length % 6 in (1, 5):
            assert gcd(residue_output-1, output) == 1
            residual = (residue_lift-1)*inverse_22 % modulus
            for q, order, first_weight in hits:
                if length % order:
                    continue
                # For odd q not dividing 22, LTE gives the valuation of sigma(23**e).
                multiple = length//order
                weight = first_weight
                while multiple % q == 0:
                    multiple //= q
                    weight += 1
                residual = residual*pow(q, -weight, modulus) % modulus
            if pow(residual, 5, modulus) == 1:
                raise ArithmeticError(f'Supplier-compatible residual at exponent {length-1}.')
            tested += 1
        residue_output = 23*residue_output % output
        residue_lift = 23*residue_lift % modulus
    return len(primes), len(hits), tested

def check_length_233_exclusion(*, recertify_floor):
    from five_thirds_length233_supports import generate_support_intervals

    check_length_233()
    if recertify_floor:
        check_prime_floor()
    check_length_233_large_output()
    check_bounded_supplier()
    rows = generate_support_intervals()
    if not rows:
        raise ArithmeticError('Expected surviving intervals before checking the 23 component.')
    counts = check_component_at_23(row.components for row in rows)
    print(f'{len(rows)} possible supports; {counts[0]} primes in the union including 5, 13 and 61, '
          f'after removing 23. Only {counts[1]} orders can occur.')
    print(f'All {counts[2]} exponents at 23 fail the residual prime test. Length 233 is excluded.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python to enable the arithmetic checks.')
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--check-gcd', action='store_true',
                        help='also reprove the factor floor through 500363689985 using python-flint')
    args = parser.parse_args()
    check_length_233_exclusion(recertify_floor=args.check_gcd)
