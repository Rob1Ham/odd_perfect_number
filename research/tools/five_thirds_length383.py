"""Transfer the length-233 support and 23-component checks to length 383.

Assume the positive 65/61 cofactor has at most eight prime divisors, 61 is
its only prime divisor one modulo three, and 383 divides its length at 61.
FiveThirdsFiftyTwoCapacity and FiveThirdsSmallNonsupplier bound the number
of live 61 suppliers by six; FiveThirdsFourSlotSupport allows at most two
primes above 10^17. The new calculations below preserve the actual exponent
at 61 throughout the range e >= 382.

The ordinary replay uses the certified progression-product floor. Append
--check-gcd to reprove it with python-flint. All other checks use Python's
standard library.
"""

from argparse import ArgumentParser
from math import ceil, floor, gcd, isqrt

from five_thirds_length233 import power_roots
from five_thirds_length233_exclusion import check_component_at_23
from five_thirds_length233_large_output import FLOOR, progression_product_gcd
from five_thirds_length233_supports import SCALE, generate_support_intervals
from five_thirds_prime_outputs import primes_through
from five_thirds_three_large import index, limit


LENGTH = 383
OUTPUT = (61**LENGTH-1)//60
PRIME_FLOOR = 1 + 2*LENGTH*32768**2


def root_floor(n, exponent):
    low = 1
    high = 1 << ((n.bit_length()+exponent-1)//exponent)
    while high-low > 1:
        middle = (low+high)//2
        if middle**exponent <= n:
            low = middle
        else:
            high = middle
    return low


def check_two_outputs():
    """Two prime factors of the geometric sum differ from the chosen supplier."""
    # A prime index gives order 383 at every output prime. The prime
    # output theorem transfers each divisor of the sum to the cofactor.
    assert LENGTH in primes_through(LENGTH) and gcd(OUTPUT, 65*61) == 1
    assert gcd(2, OUTPUT) == 1 and pow(2, OUTPUT-1, OUTPUT) != 1
    # Every composite exponent has a prime divisor. For any exponent at
    # least bit_length(OUTPUT), base two already exceeds the entire sum.
    for e in primes_through(OUTPUT.bit_length()-1):
        base = root_floor(OUTPUT, e)
        assert base**e < OUTPUT < (base+1)**e

    # Thus at least two distinct primes occur. Suppose exactly two occur,
    # one the chosen supplier: OUTPUT=p^a*q^b. The known prime floor gives
    # q>10^9; p>10^32. The low-lift divisor from cofactor_prime_length_low_lift
    # must be q, so v61(q^5-1)<=1 and 61 does not divide its multiplicity b.
    assert PRIME_FLOOR >= FLOOR > 10**9
    assert pow(OUTPUT, 60, 61**2) != 1
    assert 10**32*(10**9)**73 > OUTPUT
    modulus = 61**18
    roots = [x for b in range(1, 73) if b % 61
             for x in power_roots(5*b, pow(OUTPUT, 5, modulus), 18)]
    assert len(roots) == 1195 and min(roots) > 10**17

    # p and q exhaust the two large places. At most five more bases can
    # contribute; a small nonidentity base has fifth-power valuation <=9.
    # An identity base contributes just its length valuation. Each of the
    # seven component lengths contributes at most seven by the order count.
    assert min(x for x in power_roots(5, 1, 10) if x != 1) > 10**17
    demand = LENGTH-2
    forced_height = demand - 5*9 - 1 - 7*7
    assert forced_height == 286 and forced_height >= 192
    modulus = 61**192
    threshold = isqrt(OUTPUT)
    for x in power_roots(5, 1, 192):
        # x=1 gives first potential prime divisor modulus+1.
        assert (modulus+1 if x == 1 else x) > threshold
        assert OUTPUT*pow(x, -1, modulus) % modulus > threshold
    # A divisor and its complementary divisor cannot both exceed sqrt(OUTPUT).
    # If at least three distinct primes occur to begin with, at least two
    # already differ from the selected supplier.
    return min(roots), forced_height


def check_support_transfer(length=LENGTH, prime_floor=PRIME_FLOOR):
    """The cofactor interval and exact-component filters agree with length 233."""
    # The outside components supply e61-1 >= 381 copies. Six live bases with
    # nonidentity fifth-power valuations bounded by 63 would supply at most
    # 6*63, by high_supplier_of_live_capacity. Select a 64-lift supplier.
    demand = length-2
    assert 6*63 < demand
    supplier_floor = min(x for x in power_roots(5, 1, 27) if x != 1)
    assert 27 <= 64 and supplier_floor > 10**47

    # The same rounded interval covers 61 at all e>=length-1 and this supplier.
    # The lower endpoint omits the supplier and the upper includes it once.
    first = SCALE*index(61, 232)
    initial = SCALE*index(61, length-1)
    assert (floor(first), ceil(first)) == (floor(initial), ceil(initial))
    assert SCALE*limit(61)*limit(supplier_floor) <= ceil(first)+1
    assert prime_floor >= FLOOR

    # An exact bin has (s-1)*s^e <= 10^32. Cover all bases 5 modulo 6,
    # admitting composites as well. The two sums have coprime product
    # with every finite component, so replacing one by the other cannot
    # change any permitted ordinary prime divisor. Each finite sum is also
    # too small to contain the supplier.
    old_output = (61**233-1)//60
    modulus = old_output*((61**length-1)//60)
    residue = batch = 1
    count = 0
    s = 5
    while (s-1)*s**4 <= 10**32:
        e = 4
        while (s-1)*s**e <= 10**32:
            component = (s**(e+1)-1)//(s-1)
            assert component < supplier_floor
            batch *= component
            count += 1
            if batch.bit_length() > 3000:
                residue = residue*batch % modulus
                batch = 1
            e += 2 if e % 6 == 4 else 4
        s += 6
    assert gcd(residue*batch, modulus) == 1 and count == 425076
    return count


def check_length_383_exclusion(*, recertify_floor=False):
    if recertify_floor:
        assert progression_product_gcd(191, 64) == 6113
        assert progression_product_gcd(LENGTH, 32768) == 1
    minimum_q, height = check_two_outputs()
    finite_components = check_support_transfer()
    supports = generate_support_intervals()
    assert len(supports) == 4080
    # This includes the gcd of 23^L-1 with the actual 383 sum at every
    # permitted 25<=L<=80000, and tests the remaining supplier fifth power.
    union_size, orders, exponents = check_component_at_23(
        (row.components for row in supports), length_at_61=LENGTH)
    assert exponents == 26659
    print(f'Length {LENGTH}: progression floor {PRIME_FLOOR}; second-factor minimum {minimum_q}; '
          f'two-factor supplier height {height}.')
    print(f'{finite_components} exact ordinary components transfer all {len(supports)} supports. '
          f'The {union_size} possible primes give {orders} eligible orders at 23; '
          f'all {exponents} exponents fail.')
    return len(supports), exponents


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run ordinary Python to enable the integer certificate checks.')
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--check-gcd', action='store_true',
                        help='recertify the progression-product prime floor using python-flint')
    args = parser.parse_args()
    check_length_383_exclusion(recertify_floor=args.check_gcd)
