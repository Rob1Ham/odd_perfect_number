"""Test whether the lifted supplier can be one of only two outputs at 233.

The cofactor has at most eight distinct prime divisors, 61 as its only
prime one modulo three and at most two primes above 10**17. The Lean
weight and length estimates used below are in FiveThirdsFiftyTwoCapacity.
All modular roots are found over the field of 61 elements and lifted
uniquely because the derivative is a unit at every root.
"""

from argparse import ArgumentParser
from math import gcd, isqrt, prod

from five_thirds_three_large import TARGET, index, limit


def power_roots(exponent, target, height):
    if exponent <= 0 or height <= 0 or gcd(exponent*target, 61) != 1:
        raise ValueError('Expected a positive height and a simple unit-root equation.')
    roots = [x for x in range(1, 61) if pow(x, exponent, 61) == target % 61]
    inverse = {x: pow(exponent*pow(x, exponent-1, 61), -1, 61) for x in roots}
    modulus = 61
    for _ in range(1, height):
        higher = 61*modulus
        lifted = []
        for x in roots:
            difference = (target % higher - pow(x, exponent, higher)) % higher
            assert difference % modulus == 0
            digit = difference//modulus*inverse[x % 61] % 61
            y = x+modulus*digit
            assert 0 < y < higher and pow(y, exponent, higher) == target % higher
            lifted.append(y)
        roots = lifted
        modulus = higher
    return roots


def check_length_233():
    output = (61**233-1)//60
    # Two distinct prime factors exist by FiveThirdsResidual233Powers.
    # Suppose output = p^a q^b with p the chosen high-lift supplier.
    # The order of 61 modulo q is 233, so q is 1 modulo 466.
    # Since output^60 != 1 mod 61² and p^60 = 1 mod 61², Fermat's
    # theorem for q modulo 61 also excludes every multiple of 61 for b.
    assert 467**155 <= output < 467**156
    assert output % 61 != 0 and pow(output, 60, 61**2) != 1
    minimum_q = min(x for b in range(1, 156) if b % 61
                    for x in power_roots(5*b, output**5, 18))
    assert minimum_q == 18_614_028_647_111_430_061_186_520_013
    assert minimum_q > 10**17

    # p and q now use both positions above 10^17. Each of at most five
    # other primes besides 61 has nonidentity fifth-root valuation <=9.
    small_roots = power_roots(5, 1, 10)
    assert min(x for x in small_roots if x != 1) > 10**17
    # q^60 != 1 mod 61², so q contributes at most one beyond its length
    # valuation. Each of the seven external bases (including p) contributes
    # at most seven from its length, by the number of available targets.
    demand = 232-1
    required_height = demand-5*9-1-7*7
    assert required_height == 136

    # No divisor p>1 of the output can be a fifth root even at height 117.
    # Both the divisor and its complement have prescribed residues.
    height = 117
    modulus = 61**height
    fifth_roots = power_roots(5, 1, height)
    assert len(fifth_roots) == 5 and required_height >= height
    root = isqrt(output)
    for residue in fifth_roots:
        first_divisor = modulus+1 if residue == 1 else residue
        complement = output*pow(residue, -1, modulus) % modulus
        assert first_divisor > root and complement > root
    return minimum_q, required_height


def check_interval_control(is_prime):
    """An all-prime relaxed support for which neither proposed output divides G."""
    q, r = 33_058_754_293_712_717, 33_058_760_348_861_729
    powers = ((61, 232), (23, 40), (419, 40), (7001, 40), (145705631, 10),
              (q, 4), (r, 4))
    assert all(is_prime(p) for p, _ in powers)
    assert all(p % 6 == 5 and e % 6 in (0, 4) for p, e in powers if p != 61)
    assert q % 1398 == r % 1398 == 467
    partial = prod(index(p, e) for p, e in powers)
    assert partial < TARGET < partial*limit(10**32)
    assert pow(61, 233, q) == 4_483_245_906_606_369
    assert pow(61, 233, r) == 30_890_739_233_408_407


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python to enable the arithmetic assertions.')
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--check-interval-control', action='store_true',
                        help='also prove the primality of the seven control bases using python-flint')
    args = parser.parse_args()
    if args.check_interval_control:
        from flint import fmpz
        check_interval_control(lambda p: bool(fmpz(p).is_prime()))
        print('Verified the seven-prime interval control; both proposed output primes fail divisibility.')
    minimum, height = check_length_233()
    print(f'Under the two-factor supplier hypothesis q >= {minimum} and the supplier lifts to {height}.')
    print('All five possible divisor/complement pairs at height 117 exceed the square-root bound.')
