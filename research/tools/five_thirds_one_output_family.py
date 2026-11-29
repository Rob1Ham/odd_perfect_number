"""Apply the length-359 argument to a prime length with one named output.

Assume the two-residue 5/3 branch with at most eleven primes in 5d, hence
at most eight in the 65/61 cofactor, at most two above 10^17, and a chosen
nonidentity fifth-root supplier p > 10^32 lifting modulo 61^18. Component
length valuations at 61 are bounded by seven at each external base.

Run python3 research/tools/five_thirds_one_output_family.py for length 443.
Use --all for the checkpoint input file and its complete prime scan through
one billion. These replays use python-flint for proved primality and modular
arithmetic. No factorization of the anonymous outputs is required.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from math import ceil, floor, gcd, isqrt, prod
from pathlib import Path

from five_thirds_length233_exclusion import eligible_prime_orders
from five_thirds_length233_supports import (
    SCALE,
    TARGET,
    ceil_div,
    exponent_bands,
    multiply_up,
    strip_factors,
)
from five_thirds_prime_outputs import prime_outputs, primes_through
from five_thirds_residual_intervals import stripped_output
from five_thirds_three_large import index, limit, prime


LOW_HEIGHT = 18
LOW_MODULUS = 61**LOW_HEIGHT
# Teichmüller representatives of all 60 nonzero classes modulo 61.
UNITS = {v: pow(v, 61 ** (LOW_HEIGHT - 1), LOW_MODULUS) for v in range(1, 61)}
assert all(u % 61 == v and pow(u, 60, LOW_MODULUS) == 1 for v, u in UNITS.items())


@dataclass(frozen=True)
class FamilyCheck:
    excluded: bool
    reason: str
    intervals: int = 0
    supports: int = 0


@cache
def unit_choices(exponent_mod_60, residual_mod_61):
    return tuple(
        u for v, u in UNITS.items() if pow(v, 5 * exponent_mod_60, 61) == pow(residual_mod_61, 5, 61)
    )


def undo_61_power(target, weight):
    """Recover the principal unit y modulo 61^(18-weight) with y^(61^weight)=target."""
    if not weight:
        return target
    power = 61**weight
    y = 1
    for i in range(1, LOW_HEIGHT - weight):
        step = 61**i
        modulus = 61 ** (i + weight + 1)
        # Higher digits of y do not affect its 61^weight-th power at this
        # precision. Check every choice for the next digit for completeness.
        choices = [
            y + d * step for d in range(61) if pow(y + d * step, power, modulus) == target % modulus
        ]
        if len(choices) != 1:
            raise ArithmeticError("A principal 61-power root failed unique digit lifting.")
        y = choices[0]
    return y


@cache
def fifth_roots(height):
    """Lift one primitive fifth root by Newton doubling; all five are its powers."""
    modulus = 61**height
    y = next(v for v in range(2, 61) if pow(v, 5, 61) == 1)
    digits = 1
    while digits < height:
        digits = min(2 * digits, height)
        m = 61**digits
        y = (y - y * (pow(y, 5, m) - 1) * pow(5, -1, m)) % m
    roots = tuple(pow(y, i, modulus) for i in range(5))
    assert len({r % 61 for r in roots}) == 5 and all(pow(r, 5, modulus) == 1 for r in roots)
    return roots


def force_two_more(length, remaining, certified_floor):
    """Return a reason if two different outputs besides the named prime and p are unproved."""
    # All prime factors are 2 modulo 3. A single distinct factor of this
    # positive 1-mod-3 residual would have even multiplicity and give a square.
    if remaining % 3 != 1 or isqrt(remaining) ** 2 == remaining:
        return "The mod-three nonsquare test does not certify two distinct residual primes."
    return exclude_supplier_pair(length, remaining, certified_floor)


def exclude_supplier_pair(length, remaining, certified_floor):
    """Exclude R=p^a q^b with the chosen supplier p and one other prime q.

    Assume every prime dividing R exceeds the certified floor and is 5 mod 6.
    If R is independently known to have at least two distinct prime divisors,
    a successful test forces two distinct prime divisors besides the supplier.
    """
    unit = remaining % 61
    principal = remaining * pow(UNITS[unit], -1, LOW_MODULUS) % LOW_MODULUS
    t = 1
    while t < LOW_HEIGHT and (principal - 1) % 61 ** (t + 1) == 0:
        t += 1
    if t == LOW_HEIGHT:
        return "Residual principal unit is trivial at the available supplier precision."

    # If R=p^a q^b, v61(R^60-1)=t<18. LTE gives
    # v61(q^60-1)+v61(b)=t, even when b is a multiple of 61.
    max_b, quotient = 0, remaining
    while quotient >= certified_floor:
        max_b += 1
        quotient //= certified_floor
    principal_roots = {}
    for b in range(1, max_b + 1):
        coprime, weight = b, 0
        while coprime % 61 == 0:
            coprime //= 61
            weight += 1
        if weight >= t:
            continue
        choices = unit_choices(b % 60, unit)
        if not choices:
            continue
        if weight not in principal_roots:
            principal_roots[weight] = undo_61_power(principal, weight)
        modulus = 61 ** (LOW_HEIGHT - weight)
        # Raising a principal unit to 5 is invertible. Its b-th power must
        # therefore equal the principal part of R. Invert the coprime part.
        base = pow(principal_roots[weight], pow(coprime, -1, modulus // 61), modulus)
        for w in choices:
            x = w * base % modulus
            if x + modulus * ((5 - x) % 6) <= 10**17:
                return f"The two-factor possibility has an unresolved small output at multiplicity {b}."

    # p and q now fill the large positions. Five others contribute <=9
    # fifth-root copies apiece, q contributes <=t, and all lengths <=7*7.
    assert min(r for r in fifth_roots(10) if r != 1) > 10**17
    height = length - 2 - 5 * 9 - t - 7 * 7
    if height < 1:
        return "The component lengths leave no positive supplier-lift bound."
    modulus = 61**height
    root = isqrt(remaining)
    # Reuse a higher-precision root table across all lengths in the batch.
    for lifted in fifth_roots(1 << (height - 1).bit_length()):
        x = lifted % modulus
        if (x if x != 1 else modulus + 1) <= root or remaining * pow(x, 4, modulus) % modulus <= root:
            return "A possible supplier divisor and its complement survive their root bounds."
    return None


def support_intervals(length, known, certified_floor):
    output = (61**length - 1) // 60
    base = SCALE * index(61, min(190, length - 1))
    upper = multiply_up(ceil(SCALE * limit(61)), ceil(SCALE * limit(10**32)))
    cap = ceil(SCALE * limit(certified_floor))
    cap = multiply_up(cap, cap)
    terminals = 0
    supports = set()

    @cache
    def fixed(p, e):
        s = (p ** (e + 1) - 1) // (p - 1)
        # A sum this large could also have the supplier as an output.
        return strip_factors(s, 65 * 61 * output) if s < 10**32 else 1

    def visit(components, left, first, lo, hi):
        nonlocal terminals
        if 61 * lo >= TARGET:
            return
        high = multiply_up(hi, cap)
        if 61 * high >= TARGET:
            if left:
                return "An unbounded free-base interval remains."
            terminals += 1
            radical = prod(p for p, _ in components)
            if all(strip_factors(fixed(p, e), radical) == 1 for p, e in components if e > 0):
                supports.add(tuple(sorted((p, abs(e)) for p, e in components)))
            return
        if not left:
            return
        first = max(first, ceil_div(61 * lo, TARGET - 61 * lo))
        last = left * TARGET // (TARGET - 61 * high)
        for p in range(first + (5 - first) % 6, last + 1, 6):
            if p == known or not prime(p):
                continue
            for l, u, e in exponent_bands(p):
                issue = visit(
                    (*components, (p, e)), left - 1, p + 1, lo * l // SCALE, multiply_up(hi, u)
                )
                if issue:
                    return issue

    for l, u, e in exponent_bands(known):
        for left in range(4):
            issue = visit(((known, e),), left, 5, floor(base) * l // SCALE, multiply_up(upper, u))
            if issue:
                return terminals, supports, issue
    return terminals, supports, None


def length_ceiling_at_23(length, supports):
    """Bound e+1 for the exponent e at 23 on every remaining support."""
    # Use FiveThirdsRankHeightBound.cofactor_height_from_chosen_primes
    # with B={23,61} first. Then use the same theorem with B={61} union
    # the named ordinary bases in a row. Every member of B is <= prod B.
    assert (1040 * 23 * 61) ** (2**14) < 23**80000
    largest_power = 0
    for row in supports:
        radical = 61 * prod(p for p, _ in row)
        room = 16 - (1 + len(row))
        volume = (1040 * radical) ** (2**room)
        compulsory = 61 ** (length - 1) * prod(p**e for p, e in row if p != 23)
        largest_power = max(largest_power, volume // (1040 * compulsory))
    # Return a rounded-up ceiling so rows share a small number of lcm tables.
    return next((c for c in range(5000, 80000, 5000) if 23**c > largest_power), 80000)


@cache
def odd_length_multiple(ceiling):
    # Each admissible length e+1<=ceiling is coprime to six and divides this E.
    powers = []
    for q in primes_through(ceiling):
        if q > 3:
            power = q
            while power * q <= ceiling:
                power *= q
            powers.append(power)
    return prod(powers)


def check_at_23(length, remaining, supports):
    from flint import fmpz

    if not all(
        any(p == 23 and e >= 24 for p, e in row) and all(p == 23 or p > 61 for p, _ in row)
        for row in supports
    ):
        return "A surviving support misses the component-23 exponent or cutoff premise."
    ceiling = length_ceiling_at_23(length, supports)
    possibles = ({5, 13, 61} | {p for row in supports for p, _ in row}) - {23}
    # Order computation uses trial division of q-1. For a very large known
    # prime, use the batched gcd instead. A hit then leaves the row open.
    small_primes = {q for q in possibles if q <= 10**9}
    large_primes = possibles - small_primes
    orders = eligible_prime_orders(small_primes, ceiling)
    if any(q == 61 for q, _, _ in orders):
        return "A removable factor is not a unit modulo the supplier test modulus."
    # R contains both anonymous outputs; the named factor belongs to the
    # ordinary union and is stripped there. If this coarse gcd exceeds one,
    # individually test just that common divisor at every admissible length.
    R = fmpz(remaining * prod(large_primes))
    common = (pow(fmpz(23), fmpz(odd_length_multiple(ceiling)), R) - 1).gcd(R)
    mod = 61**8
    inverse = pow(22, -1, mod)
    small = pow(23, 25, mod)
    other = pow(fmpz(23), 25, common) if common != 1 else None
    for ell in range(25, ceiling+1):
        if ell % 6 in (1, 5):
            if common != 1 and (other - 1).gcd(common) != 1:
                return f"A residual output can divide the component at exponent {ell-1}."
            s = (small - 1) * inverse % mod
            for q, order, initial in orders:
                if ell % order == 0:
                    extra = ell // order
                    weight = initial
                    while extra % q == 0:
                        extra //= q
                        weight += 1
                    s = s * pow(q, -weight, mod) % mod
            if pow(s, 5, mod) == 1:
                return f"A supplier-compatible residual survives at exponent {ell-1}."
        small = 23 * small % mod
        if common != 1:
            other = 23 * other % common
    return None


def check_one_output_family(length, known_prime, certified_floor, *, is_prime):
    """Test one named output, possibly above the inclusive certified floor.

    The caller certifies that every other output exceeds the floor and provides
    a proof-producing primality predicate. The standalone driver proves these
    premises. A returned exclusion is conditional on the branch in the module
    description. A surviving interval is not a solution to the index equation.
    """
    if (
        length <= 61
        or length % 6 != 5
        or not is_prime(length)
        or certified_floor < 2
        or known_prime % 6 != 5
        or not is_prime(known_prime)
        or pow(61, length, known_prime) != 1
    ):
        raise ValueError("Invalid prime length, named output, or certified floor.")
    if known_prime > 10**32 and pow(known_prime, 5, 61**3) == 1:
        return FamilyCheck(False, "Possible coincidence of the supplier with the named output.")
    remaining = stripped_output(length, [known_prime])
    issue = force_two_more(length, remaining, certified_floor)
    if issue:
        return FamilyCheck(False, issue)
    count, supports, issue = support_intervals(length, known_prime, certified_floor)
    if not issue and supports:
        issue = check_at_23(length, remaining, supports)
    return FamilyCheck(
        not issue,
        issue or ("component at 23" if supports else "support intervals"),
        count,
        len(supports),
    )


def main():
    from flint import fmpz
    from five_thirds_residual_floor import progression_product

    parser = ArgumentParser(description=__doc__.splitlines()[0])
    group = parser.add_mutually_exclusive_group()
    group.add_argument(
        "--all", action="store_true", help="test all checkpoint rows after the inclusive prime scan"
    )
    group.add_argument("--length", type=int, default=443, help="test one checkpoint row (default: 443)")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run ordinary Python to retain arithmetic checks.")
    data = Path(__file__).with_name("five_thirds_one_output_rows.txt")
    rows = dict(
        tuple(map(int, line.split()))
        for line in data.read_text().splitlines()
        if line.strip() and not line.startswith("#")
    )
    bound = 10**9
    if args.all:
        scanned = set(prime_outputs(rows, bound))
        assert scanned == {(n, q) for n, q in rows.items() if q <= bound}
    else:
        if args.length not in rows:
            parser.error("Length does not belong to the one-output checkpoint.")
        n = args.length
        rows = {n: rows[n]}
        remaining = stripped_output(n, [rows[n]])
        assert gcd(remaining, progression_product(2 * n, 1, (bound - 1) // (2 * n) + 1, remaining)) == 1
    excluded = 0
    for n, q in rows.items():
        result = check_one_output_family(n, q, bound, is_prime=lambda x: bool(fmpz(x).is_prime()))
        print(n, result.reason, result.intervals, result.supports, flush=True)
        excluded += result.excluded
    print(f"Excluded {excluded} of {len(rows)} prime lengths.")
    if excluded != len(rows):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
