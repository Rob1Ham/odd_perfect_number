"""Replay local supplier checks for exact exponents four and 52 at 61."""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod


# Each entry (a, factors of p-1) certifies the order of a modulo p is p-1.
LUCAS_CERTIFICATES = {
    45889944354325354487: (5, (2, 7, 88001, 37247908184749)),
    37247908184749: (2, (2, 2, 3, 3, 347, 2981740969)),
    2981740969: (31, (2, 2, 2, 3, 3, 41413069)),
    41413069: (6, (2, 2, 3, 3, 1150363)),
    383737591: (12, (2, 3, 3, 5, 43, 229, 433)),
    11681692691969: (3, (2, 2, 2, 2, 2, 2, 2, 2, 2, 13, 1755062003)),
    1755062003: (2, (2, 877531001)),
    877531001: (3, (2, 2, 2, 5, 5, 5, 877531)),
    243128261: (3, (2, 2, 5, 67, 181439)),
    415014881: (11, (2, 2, 2, 2, 2, 5, 7, 17, 71, 307)),
    1591620881: (6, (2, 2, 2, 2, 5, 19, 1047119)),
    11405129: (3, (2, 2, 2, 7, 203663)),
    7651862945692151: (7, (2, 5, 5, 2713, 56408868011)),
    56408868011: (2, (2, 5, 11, 19, 421, 64109)),
}

# Prime base, component length and complete divisor-sum factorization.
COMPONENTS = {
    53: (13, (13, 3297113, 11681692691969)),
    1229: (5, (61, 5741, 6519941)),
    1667: (5, (61, 521, 243128261)),
    2657: (5, (61, 225341, 3627101)),
    222659: (5, (61, 61, 415014881, 1591620881)),
    11405129: (5, (61, 61, 61, 9741911, 7651862945692151)),
}


@cache
def verify_prime(p):
    if p < 10**7:
        assert p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))
        return
    a, factors = LUCAS_CERTIFICATES[p]
    assert prod(factors) == p - 1 and pow(a, p - 1, p) == 1
    for q in set(factors):
        verify_prime(q)
        assert gcd(pow(a, (p - 1) // q, p) - 1, p) == 1


def check_controls():
    target = Fraction(13 * 61**3, 131 * 21491)
    for p, (length, factors) in COMPONENTS.items():
        verify_prime(p)
        assert p % 3 == 2 and (length - 1) % 6 in (0, 4)
        assert sum(p**i for i in range(length)) == prod(factors)
        for q in factors:
            verify_prime(q)
            assert q in (13, 61) or q % 3 == 2

    for sources, weights, bound in (
        ((11405129,), (3,), Fraction(1028, 1000)),
        ((222659, 1229), (2, 1), Fraction(1029, 1000)),
        ((1229, 1667, 2657), (1, 1, 1), Fraction(1032, 1000)),
    ):
        inputs = (53, *sources)
        assert tuple(COMPONENTS[p][1].count(61) for p in inputs) == (0, *weights)
        assert tuple(COMPONENTS[p][1].count(13) for p in inputs) == (1, *(0 for p in sources))
        support = {131, 21491, *inputs}
        for p in inputs:
            support.update(set(COMPONENTS[p][1]) - {13, 61})
        for p in support:
            verify_prime(p)
            assert p % 3 == 2
        cap = prod(Fraction(p, p - 1) for p in support)
        assert cap < bound < target
        print(f"61 weights {weights}, sources {sources}, abundancy cap < {bound} < {target}")
    print("Verified all divisor-sum outputs of the selected suppliers. "
          "The other residual prime powers are unconstrained in this test.")


def check_fifth_root_lifts():
    modulus = 61
    roots = [r for r in range(2, modulus) if pow(r, 5, modulus) == 1]
    for power in range(2, 12):
        next_modulus = modulus * 61
        roots = [r + k * modulus for r in roots for k in range(61)
                 if pow(r + k * modulus, 5, next_modulus) == 1]
        modulus = next_modulus
        if power == 4:
            assert sorted(roots) == [5780052, 11381938, 12086072, 12289460]
    assert len(roots) == 4
    p = 45889944354325354487
    compatible = sorted(n for r in roots for n in range(r, p + 1, modulus) if n % 6 == 5)
    assert compatible == [p]
    verify_prime(p)
    component_sum = sum(p**i for i in range(5))
    assert component_sum % modulus == 0 and component_sum % (61 * modulus) != 0
    assert component_sum % 41 == 0 and component_sum % 41**2 != 0
    assert p % 61 != 1 and pow(p, 5, 61) == 1
    forbidden = 383737591
    verify_prime(forbidden)
    assert component_sum % forbidden == 0 and forbidden % 3 == 1 and forbidden not in (13, 61)
    print(f"At exponent four, the least eligible prime base supplying at least eleven "
          f"copies of 61 is {p}. Its component supplies exactly eleven and forces 41 "
          f"and {forbidden}. The latter rules out this supplier on the two-residue-prime branch.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python so the arithmetic assertions run.")
    check_controls()
    check_fifth_root_lifts()
