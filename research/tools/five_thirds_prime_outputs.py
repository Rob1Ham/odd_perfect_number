"""Find small prime outputs at the remaining prime lengths of the 61 component.

For an odd prime length L above 61, any output prime q has order L at 61
and q = 1 modulo 2L. A segmented sieve enumerates all such q through the
chosen bound. Everything in this module uses Python integers.
"""

from math import isqrt


def primes_through(limit):
    flags = bytearray([1])*(limit+1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit)+1):
        if flags[p]:
            flags[p*p::p] = bytes((limit-p*p)//p+1)
    return [i for i, flag in enumerate(flags) if flag]


def prime_outputs(lengths, limit):
    """Return all (L, q) with q prime up to limit and ord_q(61) = L."""
    lengths = sorted(set(lengths))
    if not lengths or limit < 2:
        return
    eligible = set(primes_through(lengths[-1]))
    if any(length <= 61 or length not in eligible for length in lengths):
        raise ValueError("Each length must be a prime greater than 61.")

    small = primes_through(isqrt(limit))
    span = 2**21  # integer width; the segment only stores odd candidates
    for first in range(1, limit+1, span):
        stop = min(first+span, limit+1)
        flags = bytearray([1])*((stop-first+1)//2)
        for p in small[1:]:
            if p*p >= stop:
                break
            multiple = max(p*p, ((first+p-1)//p)*p)
            if multiple%2 == 0:
                multiple += p
            start = (multiple-first)//2
            if start < len(flags):
                flags[start::p] = bytes((len(flags)-1-start)//p+1)
        for length in lengths:
            step = 2*length
            q0 = 1+step*max(1, (first-1+step-1)//step)
            for q in range(q0, stop, step):
                if flags[(q-first)//2] and pow(61, length, q) == 1:
                    yield length, q
