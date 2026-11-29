"""Check Question 10 for prime y <= 10,000 and 1 <= a-b <= 64 by exact integer roots."""

from math import isqrt


def primes_up_to(limit):
    is_prime = [True] * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if is_prime[p]:
            for multiple in range(p*p, limit + 1, p):
                is_prime[multiple] = False
    return [p for p in range(2, limit + 1) if is_prime[p]]


def factor(n, primes):
    factors = {}
    for p in primes:
        if p * p > n:
            break
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    if n > 1:
        factors[n] = 1
    return factors


def prime_power_times_prime(factors):
    if len(factors) == 1:
        (p, count), = factors.items()
        if count >= 2:
            yield p, count - 1, p
    if len(factors) == 2:
        for p, r in (tuple(factors), tuple(reversed(factors))):
            if factors[r] == 1:
                yield p, factors[p], r


def main():
    primes = primes_up_to(10000)
    assert len(primes) == 1229 and primes[-1] == 9973
    anchors = 0
    square_hits = []
    for y in primes:
        value = y*y + y + 1
        for p, b, r in prime_power_times_prime(factor(value, primes)):
            assert p**b * r == value
            anchors += 1
            larger_value = value
            for gap in range(1, 65):
                larger_value *= p
                disc = 4*larger_value - 3
                root = isqrt(disc)
                if root*root == disc:
                    x = (root - 1) // 2
                    assert x*x + x + 1 == larger_value
                    square_hits.append((x, y, p, r, b + gap, b))
    print(f"{anchors} admissible (y,p,b,r), {anchors * 64} discriminants")
    print("All integral (x,y,p,r,a,b):", square_hits)
    assert (anchors, square_hits) == (773, [(30, 11, 7, 19, 2, 1)])


if __name__ == "__main__":
    main()
