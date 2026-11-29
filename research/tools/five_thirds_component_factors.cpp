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

template<typename Reduce>
void list_rows(std::string_view label, Reduce reduce, unsigned cap, unsigned floor,
               const std::vector<bool>& prime) {
    if (cap >= prime.size()) throw std::runtime_error("Invalid cap");
    for (unsigned ell = 5; ell <= cap; ell += 2) {
        if (!prime[ell]) continue;
        std::vector<unsigned> factors;
        if (reduce(ell) == 1) {
            if (!allowed(ell, floor)) continue;
            factors.push_back(ell);
        }
        // Any other q has order ell at base, so q = 1 modulo 2*ell.
        bool compatible = true;
        for (Integer q = 2ULL * ell + 1; q < prime.size(); q += 2ULL * ell) {
            unsigned k = static_cast<unsigned>(q);
            if (!prime[k]) continue;
            unsigned residue = reduce(k);
            if (residue == 1 || power_mod(residue, ell, k) != 1) continue;
            if (!allowed(k, floor)) {
                compatible = false;
                break;
            }
            factors.push_back(k);
        }
        if (compatible) {
            std::cout << label << ' ' << ell;
            for (auto q : factors) std::cout << ' ' << q;
            std::cout << '\n';
        }
    }
}

void scan_base(std::string_view label, unsigned cap, unsigned floor, const std::vector<bool>& prime) {
    Integer compact = 0;
    auto parsed = std::from_chars(label.begin(), label.end(), compact);
    if (parsed.ptr != label.end() || label.empty()) throw std::runtime_error("Invalid base");
    if (parsed.ec == std::errc{}) {
        if (compact < 2) throw std::runtime_error("Invalid base");
        list_rows(label, [compact](unsigned q) { return static_cast<unsigned>(compact % q); },
                  cap, floor, prime);
        return;
    }
    if (parsed.ec != std::errc::result_out_of_range) throw std::runtime_error("Invalid base");
    // Read decimal limbs once. During reduction, r<q<=10^8, so multiplying
    // by 10^9 and adding a limb fits in a 64-bit unsigned integer.
    std::vector<unsigned> limbs;
    for (size_t i = 0; i < label.size();) {
        size_t width = i == 0 ? (label.size()-1) % 9 + 1 : 9;
        limbs.push_back(number(label.substr(i, width)));
        i += width;
    }
    list_rows(label, [&limbs](unsigned q) {
        Integer r = 0;
        for (unsigned limb : limbs) r = (r * 1000000000ULL + limb) % q;
        return static_cast<unsigned>(r);
    }, cap, floor, prime);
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
            scan_base(argv[i], number(argv[i+1]), number(argv[i+2]), prime);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
