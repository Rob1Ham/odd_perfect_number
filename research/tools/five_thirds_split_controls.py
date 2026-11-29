"""Replay local supplier checks for exact exponents four and 52 at 61."""

from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod


# This prime and its two outside outputs pass the first divisor-sum residue test.
ELEVEN_COPY_SUPPLIER = 2076347019070773114860279
LARGE_CONTROL_OUTPUT = 4229121827270733480596896975666672251492643626930502463409145320942389587481

# Each entry (a, factors of p-1) certifies the order of a modulo p is p-1.
LUCAS_CERTIFICATES = {
    17396887: (6, (2, 3, 13, 223037)),
    22440031: (3, (2, 3, 5, 499, 1499)),
    33039739: (2, (2, 3, 3, 3, 3, 3, 3, 17, 31, 43)),
    37924847: (5, (2, 59, 321397)),
    54969613: (2, (2, 2, 3, 269, 17029)),
    1310907131: (2, (2, 5, 13, 211, 47791)),
    2621814263: (5, (2, 1310907131)),
    3413236231: (6, (2, 3, 3, 5, 37924847)),
    15100497917: (2, (2, 2, 7, 31, 17396887)),
    340495806641: (6, (2, 2, 2, 2, 5, 11, 6719, 57587)),
    1337125274131: (3, (2, 3, 5, 17, 2621814263)),
    38578458263717: (2, (2, 2, 7, 1123501, 1226347)),
    1685048790347189543: (5, (2, 11, 22440031, 3413236231)),
    1777483027958070858443: (2, (2, 79, 33039739, 340495806641)),
    18131124984135759482681: (3, (2, 2, 2, 5, 269, 1685048790347189543)),
    148310501362198079632877: (2, (2, 2, 23, 59, 708251, 38578458263717)),
    ELEVEN_COPY_SUPPLIER: (7, (2, 7, 148310501362198079632877)),
    763769199499161253487353740561653: (2, (2, 2, 7, 79, 541, 35201, 18131124984135759482681)),
    293206734393230848038915828038295720455231232434648061195403793:
        (3, (2, 2, 2, 2, 137, 2382739, 54969613, 1337125274131, 763769199499161253487353740561653)),
    LARGE_CONTROL_OUTPUT:
        (3, (2, 2, 2, 5, 17, 41, 53, 9761299, 293206734393230848038915828038295720455231232434648061195403793)),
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

    second_prime = 1777483027958070858443
    later = sorted(n for r in roots for n in range(r, second_prime + 1, modulus)
                   if p < n and n % 6 == 5)
    assert len(later) == 26 and later[-1] == second_prime
    assert all(pow(2, n - 1, n) != 1 for n in later[:-1])
    verify_prime(second_prime)
    remainder = 229400133008442112218968997465822134053217345661203820742675961941
    assert sum(second_prime**i for i in range(5)) == modulus * remainder
    assert remainder % 61 != 0
    assert pow(2, remainder - 1, remainder) != 1
    print(f"The next eligible prime is {second_prime}. Fermat witnesses exclude the "
          "25 intervening integers in the eligible classes. Its geometric sum has "
          "exactly eleven copies of 61 and a composite cofactor.")


def check_two_generation_control():
    p, q = ELEVEN_COPY_SUPPLIER, LARGE_CONTROL_OUTPUT
    targets = (101, q, 71, 15100497917)
    for base in (p, *targets):
        verify_prime(base)
        assert base % 6 == 5
    assert sum(p**i for i in range(5)) == 61**11 * 101 * q
    assert sum(101**i for i in range(7)) == 71 * 15100497917
    assert p % 61 != 1 and pow(p, 5, 61) == 1

    # If p supplies 61 and 7 divides the length at 101, both geometric sums
    # divide the actual component sums. All four target primes must occur.
    sigma61 = sum(61**i for i in range(53))
    fixed_large, rem = divmod(sigma61, 107 * 2333)
    assert rem == 0  # The primality of this quotient is proved in FiveThirdsFiftyTwoPrime.lean.
    support = (61, 107, 2333, fixed_large, p, *targets)
    assert len(set(support)) == 9 and set(support).isdisjoint({3, 5, 13})
    target = Fraction(65, 61)
    cap = prod(Fraction(b, b - 1) for b in support)
    lower = prod(Fraction(b*b + b + 1, b*b) for b in support)
    # With just one extra prime x, x >= 78 misses the target and x <= 77
    # exceeds it, since all the actual exponents are even and positive.
    assert cap * Fraction(78, 77) < target < lower * Fraction(77**2 + 77 + 1, 77**2)
    print("A fourth power supplies eleven copies of 61 with exactly two other "
          "prime outputs. At length divisible by seven, its target 101 forces two "
          "more allowed outputs. The exact 65/61 index requires at least two "
          "primes beyond these nine, giving at least fourteen in the original number.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python so the arithmetic assertions run.")
    check_controls()
    check_fifth_root_lifts()
    check_two_generation_control()
