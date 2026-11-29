"""Two deficient twelve-prime integers matching four complete cofactor divisor sums.

Each N is 5*d, d=3^2*13^2*v. Both controls use exact exponent four at
61 and least ordinary cofactor prime 47. The first matches all components
along 61,131,83,47. The second has two matched components supplying 47.
The support bound here covers 13 dividing N. Run five_thirds_matched_without_thirteen.py
for the complementary case. Both commands require python-flint.
"""
from fractions import Fraction
from functools import cache
from math import ceil, gcd, prod

from flint import fmpz


def component(p, exponent):
    """The sum of every divisor of the prime power p^exponent."""
    return (fmpz(p)**(exponent + 1) - 1) // (p - 1)


@cache
def check_prime(p):
    assert fmpz(p).is_prime(), p
    return p


def quotient_prime(p, exponent, known):
    value = component(p, exponent)
    q, remainder = divmod(value, known)
    assert remainder == 0 and q > 1
    return check_prime(int(q))


def verify_candidate(name, exponents, matched):
    assert len(exponents) == 9 and exponents[61] == 4
    assert min(p for p in exponents if p != 61) == 47
    assert all(check_prime(p) and exponent >= 4 and exponent % 6 in (0, 4)
               for p, exponent in exponents.items())
    assert all(p % 6 == 5 for p in exponents if p != 61)

    # The three fixed factors outside v give precisely twelve distinct primes.
    assert {3, 5, 13}.isdisjoint(exponents)
    assert {p for p in {*exponents, 3, 13} if p % 3 == 1} == {13, 61}
    assert all(e % 2 == 0 for e in exponents.values())
    v = prod(fmpz(p)**e for p, e in exponents.items())
    d = 3**2 * 13**2 * v
    N = 5 * d

    values = {p: component(p, e) for p, e in exponents.items()}
    assert len(set(matched)) == 4
    # Checking the product accounts for every repeated prime, at its total valuation.
    joint = prod(values[p] for p in matched)
    assert (65*v) % joint == 0
    fixed_sigma = component(5, 1) * component(3, 2) * component(13, 2)
    assert (2*N) % (fixed_sigma * joint) == 0

    sigma_v = prod(values.values())
    sigma_N = fixed_sigma * sigma_v
    deficit = 2*N - sigma_N
    assert deficit > 0 and 61*sigma_v < 65*v
    # This specific missing output proves failure of exact component balance as well.
    missing = check_prime(311)
    assert values[21491] % missing == 0 and (65*v) % missing != 0
    assert sigma_N % missing == 0 and (2*N) % missing != 0
    # Exact bounds on the relative deficiency (2N-sigma(N))/N per million.
    low = int(10**6 * deficit // N)
    assert low*N <= 10**6*deficit < (low+1)*N
    print(f'{name}: four cofactor components {matched} match jointly; '
          f'the three fixed components also divide 2N jointly with them.')
    print(f'{name}: N has {N.bit_length()} bits; relative deficiency is in '
          f'[{low}/10^6, {low+1}/10^6). The missing prime is {missing} at 21491^30.')
    return v, sigma_v, N, sigma_N


def support_extensions(name, exponents):
    """Test arbitrary exponents and one extra prime after the four forced lengths.

    Let N be odd and perfect, with 13 | N.
    A multiple of a prescribed length at a source forces the entire short
    geometric sum to divide sigma(N)=2N. Every odd prime output divides N.
    Thus the nine cofactor bases and 3,5,13 are compulsory. All exponents
    except the one at 5 are even. No residue-class assumption is used.
    """
    def index(p, e):
        return Fraction(int(component(p, e)), p**e)

    def limit(p):
        return Fraction(p, p-1)

    # Each length L dividing exponent+1 gives an exponent floor L-1.
    # Only those four sources are fixed by the hypotheses. At every
    # other compulsory prime the lower bound is the ordinary square.
    sources = (61, 131, 83, 47) if name == 'chain' else (61, 131, 83, 401)
    floors = {p: exponents[p] if p in sources else 2 for p in exponents}
    outputs = {q for q in exponents if any(component(p, floors[p]) % q == 0 for p in sources)}
    assert set(floors) == outputs | set(sources)
    # Five is forced by the short component at 61. Without 3, the eleven
    # known primes leave at most two more. The largest two eligible factors
    # are bounded by the limiting indices at 7 and 11.
    assert limit(5)*limit(13)*prod(map(limit, floors))*limit(7)*limit(11) < 2
    # Three occurs evenly by Euler's form. If 5 squared also divides N,
    # even these five divisors already make its abundancy exceed two.
    assert index(3, 2)*index(5, 2)*index(13, 1)*index(47, 1)*index(61, 1) == Fraction(430528, 215025) > 2
    # Now 5 is the Euler prime and all other exponents are even.
    min_cofactor = prod(index(p, e) for p, e in floors.items())
    max_cofactor = prod(map(limit, floors))
    assert index(5, 1)*index(3, 4)*index(13, 2)*min_cofactor > 2
    # The only positive even exponent below four is two.
    prefix = index(5, 1)*index(3, 2)
    for e13 in (2, 4):
        low = prefix * index(13, e13) * min_cofactor
        high = prefix * (index(13, 2) if e13 == 2 else limit(13)) * max_cofactor
        assert low <= high < 2  # no completion on the twelve required bases alone
        # If q is the only further prime, its component is >1+1/q and <H(q).
        # Therefore low/(2-low)<q<2/(2-high). Use exact rational endpoints.
        start = int(low/(2-low))+1
        stop = ceil(2/(2-high))
        possible = [q for q in range(start, stop) if fmpz(q).is_prime() and q not in floors]
        expected = {('chain', 2): [], ('chain', 4): [193],
                    ('fork', 2): [317], ('fork', 4): []}
        assert possible == expected[name, e13]
        for q in possible:
            if name == 'chain':
                assert low * index(q, 2) > 2
            else:
                # With 47 squared, even all limiting factors fall short.
                # With 47 to at least the fourth power the minima overshoot.
                assert high * index(47, 2)/limit(47) * limit(q) < 2
                assert low * index(47, 4)/index(47, 2) * index(q, 2) > 2
        print(f'{name}, exponent at 13 {"=2" if e13 == 2 else ">=4"}: '
              f'candidate additional primes {possible}; all excluded.')
    print(f'{name}: with 13 dividing N these four lengths force at least 14 distinct primes.')


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    assert component(61, 4) == 5*131*21491
    a = quotient_prime(131, 40, 83)
    b = quotient_prime(83, 22, 47)
    common = {61: 4, 131: 40, 21491: 30, 83: 22, 47: 4, a: 4, b: 4}
    assert len(common) == 7

    # At each of the first three sources the next prime in the chain is forced.
    c = quotient_prime(47, 138, 51431)
    chain = {**common, 47: 138, 51431: 4, c: 4}
    verify_candidate('Four-source chain', chain, (61, 131, 83, 47))

    # Raising the failing exponent at 21491 to 52 removes 311. Its entire
    # 226-digit component then has no prime divisor in the candidate support.
    repaired = chain.copy()
    repaired[21491] = 52
    missing_sum = component(21491, 52)
    assert len(str(missing_sum)) == 226 and missing_sum % 311 != 0
    assert gcd(int(missing_sum), 65*prod(repaired)) == 1
    assert 61*prod(component(p, e) for p, e in repaired.items()) < 65*prod(
        fmpz(p)**e for p, e in repaired.items())

    # Here 83 and 401 both supply 47. Their product uses exactly two copies.
    t = quotient_prime(401, 22, 47)
    shared = {**common, 401: 22, t: 4}
    target = component(83, 22) * component(401, 22)
    assert target % 47**2 == 0 and target % 47**3 != 0 and shared[47] == 4
    verify_candidate('Shared output 47', shared, (61, 131, 83, 401))
    support_extensions('chain', chain)
    support_extensions('fork', shared)


if __name__ == '__main__':
    verify()
