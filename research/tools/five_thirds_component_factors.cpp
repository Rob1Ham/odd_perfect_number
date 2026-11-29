// List the admissible prime-index components and all their prime divisors
// up to a cutoff, for the cofactor prefix 41, 47, 61.
#include <charconv>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string_view>
#include <vector>

using Integer = std::uint64_t;

unsigned number(std::string_view s) {
    unsigned result = 0;
    auto parsed = std::from_chars(s.data(), s.data() + s.size(), result);
    if (parsed.ec != std::errc{} || parsed.ptr != s.data() + s.size())
        throw std::runtime_error("Invalid integer");
    return result;
}

Integer power_mod(Integer base, unsigned exponent, unsigned prime) {
    Integer result = 1;
    base %= prime;
    while (exponent) {
        if (exponent & 1) result = result * base % prime;
        exponent /= 2;
        base = base * base % prime;
    }
    return result;
}

bool allowed(unsigned q, unsigned floor) {
    return q == 5 || q == 13 || q == 41 || q == 47 || q == 61 ||
           (q >= floor && q % 3 == 2);
}

void list_rows(unsigned base, unsigned cap, unsigned floor,
               const std::vector<bool>& prime) {
    if (cap >= prime.size() || base < 2) throw std::runtime_error("Invalid cap or base");
    for (unsigned ell = 5; ell <= cap; ell += 2) {
        if (!prime[ell]) continue;
        std::vector<unsigned> factors;
        if ((base - 1) % ell == 0) {
            if (!allowed(ell, floor)) continue;
            factors.push_back(ell);
        }
        // Any other q has order ell at base, so q = 1 modulo 2*ell.
        bool compatible = true;
        for (Integer q = 2ULL * ell + 1; q < prime.size(); q += 2ULL * ell) {
            unsigned k = static_cast<unsigned>(q);
            if (!prime[k] || (base - 1) % k == 0 || power_mod(base, ell, k) != 1) continue;
            if (!allowed(k, floor)) {
                compatible = false;
                break;
            }
            factors.push_back(k);
        }
        if (compatible) {
            std::cout << base << ' ' << ell;
            for (auto q : factors) std::cout << ' ' << q;
            std::cout << '\n';
        }
    }
}

int main(int argc, char** argv) {
    if (argc < 5 || (argc - 2) % 3 != 0) return 2;
    try {
        unsigned cutoff = number(argv[1]);
        if (cutoff < 5 || cutoff > 100000000) throw std::runtime_error("Unsupported cutoff");
        std::vector<bool> prime(cutoff + 1, true);
        prime[0] = prime[1] = false;
        for (Integer p = 2; p * p <= cutoff; ++p)
            if (prime[p]) for (Integer q = p * p; q <= cutoff; q += p) prime[q] = false;
        for (int i = 2; i < argc; i += 3)
            list_rows(number(argv[i]), number(argv[i+1]), number(argv[i+2]), prime);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
