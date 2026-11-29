// Enumerate the distinct prime divisors through an inclusive bound of
// Phi_n(base) for prime n. Build with c++ -O3 -std=c++17.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using Word = std::uint64_t;
using DoubleWord = __uint128_t;
constexpr Word maxBound = 500363689985;

Word parse(std::string_view input) {
    Word result;
    auto [end, error] = std::from_chars(input.data(), input.data() + input.size(), result);
    if (error != std::errc{} || end != input.data() + input.size())
        throw std::invalid_argument("expected an unsigned decimal integer");
    return result;
}

std::vector<unsigned> sievePrimes(Word bound) {
    unsigned limit = 0;
    while (Word(limit + 1) * (limit + 1) <= bound) ++limit;
    std::vector<bool> composite(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (Word t = Word(p) * p; t <= limit; t += p) composite[t] = true;
    }
    return primes;
}

bool primeLength(unsigned n) {
    if (n < 2) return false;
    for (unsigned p = 2; p * p <= n; ++p)
        if (n % p == 0) return false;
    return true;
}

// Invert a mod p by Euclid. The caller supplies a prime p and 0<a<p.
unsigned inverse(unsigned a, unsigned p) {
    std::int64_t r = p, s = a, u = 0, v = 1;
    while (s) {
        auto k = r / s;
        auto remainder = r - k * s, coefficient = u - k * v;
        r = s;
        s = remainder;
        u = v;
        v = coefficient;
    }
    return static_cast<unsigned>(u < 0 ? u + p : u);
}

struct Mark {
    unsigned prime;
    Word next;
};

// z is less than 61*q^2 < 2^84. With reciprocal=floor(2^96/q), the
// quotient floor(z*reciprocal/2^96) is at most one below floor(z/q).
// Splitting z into two 64-bit words gives this quotient with no overflow.
Word reduceWide(DoubleWord z, Word q, Word reciprocal) {
    DoubleWord lowProduct = DoubleWord(Word(z)) * reciprocal;
    DoubleWord high = (z >> 64) * reciprocal + (lowProduct >> 64);
    Word quotient = Word(high >> 32);
    Word remainder = Word(z - DoubleWord(quotient) * q); // 0 <= remainder < 2*q
    return remainder >= q ? remainder - q : remainder;
}

struct Power {
    Word initial = 1;
    std::vector<unsigned> multipliers;

    Power(unsigned n, unsigned base) {
        // Read the longest available binary prefix e<=10; 61^10 fits a word.
        unsigned mask = 1;
        while (2 * mask <= n) mask *= 2;
        unsigned e = 0;
        while (mask) {
            unsigned digit = (n & mask) != 0;
            if (2 * e + digit > 10) break;
            e = 2 * e + digit;
            mask /= 2;
        }
        for (unsigned i = 0; i < e; ++i) initial *= base;
        for (; mask; mask /= 2) multipliers.push_back((n & mask) ? base : 1);
    }

    bool isOne(Word q) const {
        Word x = initial % q;
        if (q <= (Word(1) << 32)) {
            for (unsigned m : multipliers) {
                x = (x*x) % q;
                if (m != 1) x = (x*m) % q;
            }
        } else {
            Word reciprocal = Word((DoubleWord(1) << 96) / q); // fits since q>2^32
            for (unsigned m : multipliers)
                x = reduceWide(DoubleWord(x) * x * m, q, reciprocal);
        }
        return x == 1;
    }
};

std::vector<Word> scan(unsigned base, unsigned n, Word bound, const std::vector<unsigned>& primes) {
    std::vector<Word> result;
    if (n == 2) {
        for (auto q : {2u, base == 23 ? 3u : 31u}) if (q <= bound) result.push_back(q);
        return result;
    }
    // For q|(base-1), Phi_n(base) is n modulo q. All other prime divisors give
    // the base exact order n, so q=2*n*k+1 for k>=1 (n is an odd prime).
    if ((base-1) % n == 0 && n <= bound) result.push_back(n);
    if (bound < 2*n + 1) return result;
    const unsigned step = 2*n;
    const Word last = (bound - 1) / step;
    const Power exponent(n, base);
    std::vector<Mark> marks;
    for (auto p : primes) {
        unsigned a = step % p;
        if (a == 0) continue;
        Word k = p - inverse(a, p); // 1+step*k is zero modulo p
        Word minimum = (Word(p)*p - 1 + step - 1) / step;
        if (k < minimum) k += ((minimum - k + p - 1) / p) * p;
        marks.push_back({p, k}); // start at q>=p^2 and retain q=p itself
    }
    constexpr Word block = 1 << 20;
    std::vector<unsigned char> composite(std::min(block, last));
    for (Word first = 1; first <= last; first += block) {
        Word end = std::min(first + block, last + 1);
        std::fill_n(composite.begin(), end - first, 0);
        for (auto& mark : marks) {
            if (Word(mark.prime)*mark.prime > 1 + step*(end-1)) break;
            Word k = mark.next;
            for (; k < end; k += mark.prime) composite[k - first] = 1;
            mark.next = k;
        }
        for (Word k = first; k < end; ++k) {
            if (composite[k - first]) continue;
            Word q = 1 + step*k;
            if ((base-1) % q != 0 && exponent.isOne(q)) result.push_back(q);
        }
    }
    return result;
}

int main(int argc, char** argv) {
    try {
        int first = 1;
        unsigned base = 61;
        if (argc > 1 && std::string_view(argv[1]) == "--base23") {
            base = 23;
            ++first;
        }
        if (argc < first + 2)
            throw std::invalid_argument("usage: scan [--base23] INCLUSIVE_BOUND PRIME_LENGTH...");
        Word bound = parse(argv[first]);
        if (bound > maxBound) throw std::invalid_argument("bound exceeds 500363689985");
        auto primes = sievePrimes(bound);
        const Word maxLength = base == 23 ? 11657 : 11057;
        for (int i = first + 1; i < argc; ++i) {
            Word n = parse(argv[i]);
            if (n > maxLength || !primeLength(static_cast<unsigned>(n)))
                throw std::invalid_argument("length must be prime and within the supported range");
            auto factors = scan(base, static_cast<unsigned>(n), bound, primes);
            std::cout << n;
            for (Word factor : factors) std::cout << ' ' << factor;
            std::cout << std::endl;
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
    return 0;
}
