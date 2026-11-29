// Compare all nonempty selections from a pair of sources on each side.
// Each source file gives its row count followed by the two unsigned halves
// of each quadratic-character vector. The empty choice is added here.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Vector = std::array<Word, 2>;
using Rows = std::vector<Vector>;

Rows read_rows(const char* filename) {
    std::ifstream file(filename);
    std::size_t count;
    if (!(file >> count) || count == 0)
        throw std::runtime_error("Missing or empty character group " + std::string(filename));
    Rows rows{{0, 0}};
    rows.reserve(count + 1);
    for (std::size_t i = 0; i < count; ++i) {
        Word high, low;
        if (!(file >> high >> low) || (high == 0 && low == 0))
            throw std::runtime_error("Malformed row or nontrivial zero vector");
        rows.push_back({low, high});
    }
    std::string extra;
    if (file >> extra)
        throw std::runtime_error("Unexpected trailing character data");
    return rows;
}

Vector sum(const Vector& a, const Vector& b) {
    return {a[0] ^ b[0], a[1] ^ b[1]};
}

// Each set bit records an actual projection of a left-side sum. A match
// on both projections still requires an exact 128-bit comparison.
class PairTable {
    static constexpr unsigned bits = 24;
    static constexpr Word mask = (Word(1) << bits) - 1;
    std::vector<Word> first, second;
    Rows keys;

    static void mark(std::vector<Word>& filter, Word x) {
        Word idx = x & mask;
        filter[idx / 64] |= Word(1) << (idx % 64);
    }
    static bool marked(const std::vector<Word>& filter, Word x) {
        Word idx = x & mask;
        return (filter[idx / 64] >> (idx % 64)) & 1;
    }
public:
    PairTable(const Rows& a, const Rows& b)
        : first((mask + 1) / 64), second((mask + 1) / 64) {
        keys.reserve(a.size() * b.size());
        for (const auto& x : a) for (const auto& y : b) {
            Vector k = sum(x, y);
            if (k == Vector{0, 0} && x != Vector{0, 0})
                throw std::runtime_error("Nonempty left pair is zero");
            keys.push_back(k);
            mark(first, k[0]);
            mark(second, k[0] >> 32);
        }
        std::sort(keys.begin(), keys.end());
    }

    void verify(const Rows& a, const Rows& b) const {
        for (const auto& x : a) for (const auto& y : b) {
            if (x == Vector{0, 0} && y == Vector{0, 0})
                continue;
            Vector k = sum(x, y);
            if (marked(first, k[0]) && marked(second, k[0] >> 32) &&
                std::binary_search(keys.begin(), keys.end(), k))
                throw std::runtime_error("Nonempty character selection is dependent");
        }
        std::cout << "Only the empty choice matches across " << keys.size()
                  << " and " << a.size() * b.size() << " pairs.\n";
    }
};

int main(int argc, char** argv) {
    if (argc < 5 || (argc - 3) % 2 != 0)
        return 2;
    try {
        PairTable table(read_rows(argv[1]), read_rows(argv[2]));
        for (int i = 3; i < argc; i += 2)
            table.verify(read_rows(argv[i]), read_rows(argv[i + 1]));
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
