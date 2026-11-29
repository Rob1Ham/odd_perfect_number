"""Replay local supplier factorizations and exact cofactor-index checks."""

from fractions import Fraction
from functools import cache
from math import ceil, floor, gcd, isqrt, prod


# This prime and its two outside outputs pass the first divisor-sum residue test.
ELEVEN_COPY_SUPPLIER = 2076347019070773114860279
LARGE_CONTROL_OUTPUT = 4229121827270733480596896975666672251492643626930502463409145320942389587481

TWELVE_COPY_SUPPLIER = 26498548544384148032882699
TWELVE_COPY_OUTPUT = 4530503473794986820889863187894468962798285676552626028757281271709004529337041

# Each entry (a, factors of p-1) certifies the order of a modulo p is p-1.
LUCAS_CERTIFICATES = {
    138945551: (29, (2, 5, 5, 2778911)),
    201815909: (2, (2, 2, 7, 7, 17, 37, 1637)),
    301990349: (2, (2, 2, 11, 11, 623947)),
    31406996297: (3, (2, 2, 2, 13, 301990349)),
    60732340327: (3, (2, 3, 3, 3, 7, 1489, 107903)),
    188441977783: (5, (2, 3, 31406996297)),
    323824851129646973: (2, (2, 2, 7, 17, 1409, 6007, 6547, 12277)),
    131180933388040336796449: (7, (2, 2, 2, 2, 2, 3, 61, 7951, 14951, 188441977783)),
    6336002165857133319624383: (5, (2, 7, 7, 11, 227, 479, 33751, 631817, 2534879)),
    TWELVE_COPY_SUPPLIER: (2, (2, 101, 131180933388040336796449)),
    50969837846757574933517513135909864191345757:
        (2, (2, 2, 31, 73, 14633, 60732340327, 6336002165857133319624383)),
    86142194210867151467424042118351740639088738302749798479909109:
        (2, (2, 2, 17, 769, 232607, 138945551, 50969837846757574933517513135909864191345757)),
    TWELVE_COPY_OUTPUT:
        (3, (2, 2, 2, 2, 5, 383, 503, 6607, 516499, 86142194210867151467424042118351740639088738302749798479909109)),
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


def check_twelve_copy_control():
    p, q = TWELVE_COPY_SUPPLIER, TWELVE_COPY_OUTPUT
    for base in (p, 41, q, 579281, 201815909, 323824851129646973):
        verify_prime(base)
        assert base % 6 == 5
    assert sum(p**i for i in range(5)) == 61**12 * 41 * q
    assert p % 61 != 1 and pow(p, 5, 61) == 1
    assert len({p, 5, 13, 61, 41, q}) == 6
    # At 41 there are compatible choices with and without the single available 5.
    assert sum(41**i for i in range(5)) == 5 * 579281
    assert sum(41**i for i in range(17)) == 201815909 * 323824851129646973
    # If 5 is spent at 41, the length at the other target q cannot be a
    # multiple of five: q=1 mod 5 and the exact cofactor has v5(sigma(v))=1.
    assert q % 5 == 1 and 41 % 5 == 1
    # At length 53 on 61, reserve the two forced primes from length 17 at
    # 41. Even allowing just one more prime fails on both sides of 80.7.
    large = ((61**53 - 1)//60)//(107*2333)
    support = (61, 107, 2333, large, p, 41, q, 201815909, 323824851129646973)
    assert len(set(support)) == 9 and set(support).isdisjoint({3, 5, 13})
    lower = prod(Fraction(t*t+t+1, t*t) for t in support)
    cap = prod(Fraction(t, t-1) for t in support)
    assert cap * Fraction(81, 80) < Fraction(65, 61) < lower * Fraction(80**2+80+1, 80**2)
    print("The twelve-copy supplier has exactly two outside outputs, 41 and a "
          "certified prime. Both lengths five and seventeen at 41 have complete "
          "allowed outputs. Length seventeen on the length-53 branch needs at "
          "least fourteen distinct primes in the original number.")


def check_eighteen_copy_control(prove_primes=False):
    p = 6245429623310400092115364583544486209
    q, remainder = divmod(sum(p**i for i in range(5)), 41 * 61**18)
    assert remainder == 0 and q % 61 != 0
    assert p > 10**32 and p % 61 != 1 and p % 6 == q % 6 == 5
    if prove_primes:
        from flint import fmpz

        assert fmpz(p).is_prime() and fmpz(q).is_prime()
        print("FLINT proved primality of the eighteen-copy supplier and its large output.")

    Q = (61**107 - 1) // 60  # Proven prime in FiveThirdsLength107.lean.
    target = Fraction(65, 61)
    for outputs, expected in [
        ((579281,), [(47, 1276), (53, 308), (59, 192), (71, 123), (83, 98), (89, 91)]),
        ((201815909, 323824851129646973), []),
    ]:
        length = 5 if len(outputs) == 1 else 17
        outside = 5 if length == 5 else 1
        assert sum(41**i for i in range(length)) == outside * prod(outputs)
        for z in outputs:
            verify_prime(z)
        known = (61, Q, p, 41, q, *outputs)
        assert len(set(known)) == len(known) and set(known).isdisjoint({3, 5, 13})
        # The intervals hold for any three distinct primes above the cutoff,
        # disjoint from 41, 61 and the compulsory outputs by their sizes.
        cutoff = 10**18
        assert min(Q, p, q) > cutoff and max(outputs) < cutoff
        fixed = (61, 41, *outputs)
        low = prod(Fraction(z**5 - 1, (z-1)*z**4) for z in fixed)
        high = prod(Fraction(z, z-1) for z in fixed) * Fraction(cutoff, cutoff-1)**3
        assert low < high < target
        # For a single additional base, 1+1/b <= H(b^e) < b/(b-1).
        assert ceil(low / (target-low)) == floor(target / (target-high)) == 45
        if length == 17:
            continue  # 45 is composite, and at most one free position remains.
        # For two ordered free primes a <= b, (1-1/a)^2 >= 1-2/a.
        # Thus a <= 2T/(T-high). The lower endpoint 45 still applies.
        rows = []
        for a in range(45, int(2*target / (target-high)) + 1):
            if a % 6 != 5 or any(a % d == 0 for d in range(2, isqrt(a)+1)):
                continue
            lo = low * Fraction(a**5-1, (a-1)*a**4)
            hi = high * Fraction(a, a-1)
            assert lo < hi < target
            b = ceil(lo / (target-lo))
            assert b == floor(target / (target-hi))
            assert lo * Fraction(b**5-1, (b-1)*b**4) > target
            rows.append((a, b))
        assert rows == expected
    print("With three cofactor primes above 10^18, lengths divisible by five or seventeen "
          "at 41 require at least twelve distinct primes in the original number. "
          "This includes the exact eighteen-copy control with 107 dividing the length at 61.")


def check_three_large_with_41():
    """Exclude zero to three further primes once the exponent at 41 is at least six."""
    target = Fraction(65, 61)

    def index(p, e):
        return Fraction(p**(e+1)-1, (p-1)*p**e)

    def limit(p):
        return Fraction(p, p-1)

    # At 47 and 53, the only positive eligible exponents below ten are four
    # and six. The last row forces 29 and a divisor with excessive index.
    for p, length, q in [(47, 5, 31), (47, 7, 43), (53, 5, 5581), (53, 7, 29)]:
        verify_prime(q)
        assert sum(p**i for i in range(length)) % q == 0
        assert q % 3 == 1 and q != 61 or index(61, 4)*index(p, 4)*index(q, 4) > target

    def exclude(first, slots, low, high):
        if low >= target:
            return
        if slots == 0:
            assert high <= target, (first, low, high)
            return
        # If high reached the target, arbitrarily large next primes could
        # remain. Check this at every prefix before computing a finite cap.
        assert high < target, (first, slots, low, high)
        first = max(first, ceil(low/(target-low)))
        # For remaining primes at least a, Bernoulli gives
        # 1-slots/a <= (1-1/a)^slots <= high/target.
        last = floor(slots*target/(target-high))
        for p in range(first+(5-first)%6, last+1, 6):
            if any(p % d == 0 for d in range(2, isqrt(p)+1)):
                continue
            e = 10 if p in (47, 53) else 4
            exclude(p+1, slots-1, low*index(p, e), high*limit(p))

    low = index(61, 106)*index(41, 6)
    high = limit(61)*limit(41)*limit(10**18)**3
    for slots in range(4):
        exclude(5, slots, low, high)
    print("At exponent at least 106 on 61 and at least six on 41, three cofactor "
          "primes above 10^18 leave no completion with at most eight cofactor primes. "
          "The separate length-five test covers exact exponent four on 41.")


def check_odd_square_controls():
    def phi(x):
        return (((x+1)*x+1)*x+1)*x+1

    assert phi(9) == 61*11**2 and phi(-3) == 61
    # A rational point is a 3-adic unit in the required residue class.
    assert phi(Fraction(-65, 47)) == 61*Fraction(451, 47**2)**2
    assert (-65 * pow(47, -1, 3)) % 3 == 2
    # An integral solution at odd weight must be 1 mod 4, since at 3 mod 4
    # the fifth sum is 1 mod 8 whereas 61 times an odd square is 5 mod 8.
    assert all(phi(x) % 8 == 1 for x in (3, 7))
    assert {61*y*y % 8 for y in (1, 3, 5, 7)} == {5}
    assert {phi(x) % 25 for x in range(1, 25, 5)} == {5}
    assert 5 not in {61*y*y % 25 for y in range(25)}
    modulus = 12 * 61
    starts = [x for x in range(5, modulus, 12) if phi(x) % 61 == 0]
    assert len(starts) == 4
    # Each 61-adic root is simple, including if a particular odd valuation
    # is prescribed. The bounded scan makes no assumption that x is prime.
    assert all((4*x**3 + 3*x**2 + 2*x + 1) % 61 for x in starts)
    for start in starts:
        for x in range(start, 25_000_001, modulus):
            remainder = phi(x) // 61
            assert isqrt(remainder)**2 != remainder
    print("No positive integer x=5 modulo 6 up to 25,000,000 has fifth sum 61 times "
          "a square. The rational point -65/47 meets the residue at 3.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python so the arithmetic assertions run.")
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prove-eighteen-primes", action="store_true",
                        help="repeat the two large primality proofs using python-flint")
    args = parser.parse_args()
    check_controls()
    check_fifth_root_lifts()
    check_two_generation_control()
    check_twelve_copy_control()
    check_eighteen_copy_control(args.prove_eighteen_primes)
    check_three_large_with_41()
    check_odd_square_controls()
