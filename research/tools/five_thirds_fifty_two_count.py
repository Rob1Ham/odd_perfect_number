"""Exact-rational replay for the proposed twelve-prime bound when 53 divides v_61(d)+1.

For a two-residue-prime 5/3 witness, write N=5*3^2*13^2*v with
61*sigma(v)=65*v. Put e=v_61(v); since 53 divides e+1, e>=52 and
sigma(61^52) divides sigma(61^e). Seven fixed primes are 3,5,13,61,107,2333,P.
If N has at most eleven primes, at most four primes lie outside this set.
At exact exponent 52, fifty_two_external_supply requires these primes
to supply 51 copies of 61. In general the equation requires e-1 copies,
and length_fifty_three_nonsuppliers excludes the same three output bases
at every exponent. At least one outside supplier contributes thirteen or more.

Let L be that supplier's exponent plus one. If 61^6 divides L, the primitive
divisor theorem at order 61^6 forces a target q=1 mod 61^6. It divides the
supplier's divisor sum, hence 65*v. None of the fixed primes is 1 mod 61.
Otherwise v_61(L) is at most five. A base one modulo 61 supplies only
v_61(L) copies; any nonidentity supplier has order five since L is coprime
to six and the order divides 60. Lifting the exponent gives
v_61(sigma(p^e)) = v_61(p^5-1) + v_61(L). Thus 61^6 divides p^5-1 in
this case. The four root classes checked here force p above 10^9.

Reserve this outside prime Q and the fixed prime P. There are at most three
free primes. Each is 5 mod 6, is coprime to five and has even exponent at
least four. If 29 occurs the project has proved its exponent is at least 18;
the replay needs only six. The routine below verifies all numerical parts.
"""

from fractions import Fraction
from math import prod

from five_thirds_arithmetic import abundancy


LARGE_PRIME = 2799184268335147360617347079224746490992349612030418707511487619441500331513883799676243
CUTOFF = 10**9
TARGET = Fraction(65, 61)


def limit(p):
    """Strict upper bound on the abundancy of any finite power of p."""
    return Fraction(p, p - 1)


def check_large_outside_prime():
    assert (61**53 - 1) // 60 == 107 * 2333 * LARGE_PRIME
    assert all(p % 61 != 1 for p in (3, 5, 13, 61, 107, 2333, LARGE_PRIME))
    assert 61**6 > CUTOFF and LARGE_PRIME > CUTOFF
    modulus = 61
    roots = [r for r in range(2, modulus) if pow(r, 5, modulus) == 1]
    for _ in range(5):
        higher = 61 * modulus
        roots = [r + digit * modulus for r in roots for digit in range(61)
                 if pow(r + digit * modulus, 5, higher) == 1]
        modulus = higher
    assert sorted(roots) == [20115543070, 24145386935, 29054354470, 29725464246]
    assert min(roots) > CUTOFF


def eligible(n):
    # Relax primality. This retains all the allowed free primes.
    return n % 6 == 5 and n % 5 != 0


def check_slots(exponent_at_29):
    # The omitted components P and Q have abundancy >1. Their upper
    # limits are each at most limit(CUTOFF), since P,Q exceed the cutoff.
    lower = prod(abundancy(p, 4) for p in (61, 107, 2333))
    upper = prod(limit(p) for p in (61, 107, 2333, CUTOFF, CUTOFF))
    assert lower * abundancy(23, 4) > TARGET  # the first free prime is at least 29
    assert upper * limit(29) < TARGET        # zero or one free prime cannot suffice
    assert upper * limit(83)**3 < TARGET     # a < 83
    assert upper * limit(29) * limit(1000)**2 < TARGET  # b < 1000 with three slots
    survivors = []

    # Given an initial product bounded above by U, the last prime x
    # must satisfy limit(x)>R=TARGET/U. Only when R>1 can we infer
    # x<R/(R-1). With R<=1 the row stays unresolved unless its finite
    # lower bound already reaches TARGET. The checks explicitly keep it.
    def test_last(prefix, lo, hi):
        previous = prefix[-1]
        if lo >= TARGET or hi * limit(previous) <= TARGET:
            return
        ratio = TARGET / hi
        if ratio <= 1:
            survivors.append((*prefix, None))
            return
        cap = ratio / (ratio - 1)
        n = cap.numerator // cap.denominator
        n -= (n - 5) % 6
        if n > previous and lo * abundancy(n, 4) < TARGET:
            survivors.append((*prefix, n))

    for a in range(29, 83):
        if not eligible(a):
            continue
        lo = lower * abundancy(a, exponent_at_29 if a == 29 else 4)
        hi = upper * limit(a)
        test_last((a,), lo, hi)
        for b in range(a + 1, 1000):
            if eligible(b):
                test_last((a, b), lo * abundancy(b, 4), hi * limit(b))
    return survivors


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use ordinary Python so the arithmetic assertions run.")
    check_large_outside_prime()
    assert check_slots(6) == []
    control = check_slots(4)
    assert any(row[:2] == (29, 491) for row in control)
    print("All zero-, one-, two- and three-free-prime cases excluded when 53 divides v_61(d)+1.")
    print(f"Using exponent four at 29 instead leaves {len(control)} endpoint rows.")
