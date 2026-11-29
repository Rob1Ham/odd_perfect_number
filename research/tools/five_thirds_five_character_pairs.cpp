// Test independence of quadratic-character vectors for five component sources.
// Input files start with their record counts. Pairs are sorted (x,y); a row is
// (base, prime index, high 64 bits, low 64 bits, first outside prime, second).
// A missing outside prime is zero. The first character, at 3, is the top bit.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Word = std::uint64_t;
using Prime = std::uint32_t;
using Pair = std::pair<Prime, Prime>;

template<class T>
T number(std::istream& input) {
    std::string token;
    T value{};
    if (!(input >> token)) throw std::runtime_error("Missing number in input");
    const auto end = token.data() + token.size();
    const auto parsed = std::from_chars(token.data(), end, value);
    if (parsed.ec != std::errc{} || parsed.ptr != end)
        throw std::runtime_error("Invalid unsigned number: " + token);
    return value;
}

void check_end(std::istream& input) {
    std::string extra;
    if (input >> extra || !input.eof()) throw std::runtime_error("Unexpected trailing data");
}

struct Row {
    Prime index; // Index zero denotes the empty selection.
    Word high, low;
    Prime first, second;

    bool odd() const { return (high >> 63) != 0; }
    bool fits(Pair pair) const {
        auto allowed = [pair](Prime q) { return q == 0 || q == pair.first || q == pair.second; };
        return allowed(first) && allowed(second);
    }
};
constexpr Row empty{0, 0, 0, 0, 0};
using Rows = std::vector<Row>;
using Groups = std::map<Prime, Rows>;

std::vector<Pair> read_pairs(const char* path) {
    std::ifstream input(path);
    const auto count = number<std::uint32_t>(input);
    if (!count) throw std::runtime_error("Empty pair list");
    std::vector<Pair> pairs;
    for (std::uint32_t i = 0; i < count; ++i) {
        const auto x = number<Prime>(input);
        const auto y = number<Prime>(input);
        const Pair pair{x, y};
        if (x <= 61 || x >= y || (!pairs.empty() && pairs.back() >= pair))
            throw std::runtime_error("Unordered or invalid prime pair");
        pairs.push_back(pair);
    }
    check_end(input);
    return pairs;
}

Groups read_rows(const char* path, const std::vector<Pair>& pairs) {
    std::map<Prime, std::vector<Pair>> permitted;
    for (const auto& pair : pairs)
        for (const auto p : {41U, 47U, 61U, pair.first, pair.second})
            permitted[p].push_back(pair);

    std::ifstream input(path);
    const auto count = number<std::uint32_t>(input);
    Groups groups;
    Pair previous{0, 0};
    for (std::uint32_t i = 0; i < count; ++i) {
        const auto p = number<Prime>(input);
        Row row{number<Prime>(input), number<Word>(input), number<Word>(input),
                number<Prime>(input), number<Prime>(input)};
        const Pair key{p, row.index};
        if (!permitted.count(p) || key <= previous || row.index < 5 || row.index % 2 == 0)
            throw std::runtime_error("Invalid source or unordered component index");
        if (!row.high && !row.low) throw std::runtime_error("Unexpected nonempty zero vector");
        if ((row.second && (!row.first || row.first >= row.second)) ||
            (row.first && std::none_of(permitted.at(p).begin(), permitted.at(p).end(),
                                       [&row](Pair pair) { return row.fits(pair); })))
            throw std::runtime_error("Incompatible outside prime tags");
        groups[p].push_back(row);
        previous = key;
    }
    check_end(input);
    if (groups.size() != permitted.size()) throw std::runtime_error("Missing source rows");
    return groups;
}

// The zero row lets the meet detect dependence in proper subsets as well.
Rows select_rows(const Rows& source, Pair pair, bool even_only = false) {
    Rows selected{empty};
    for (const auto& row : source) {
        if ((pair.first == 0 || row.fits(pair)) && (!even_only || !row.odd()))
            selected.push_back(row);
    }
    return selected;
}

struct Dependence : std::runtime_error { using std::runtime_error::runtime_error; };

class PairTable {
    struct Entry { Word low; std::uint32_t i, j; };
    static constexpr unsigned filter_bits = 26, prefix_bits = 22;
    static constexpr Word filter_mask = (Word(1) << filter_bits) - 1;
    Rows first, second;
    std::vector<Entry> keys;
    std::vector<Word> lower_filter, upper_filter;
    std::vector<std::uint32_t> prefix;

    static void mark(std::vector<Word>& filter, Word key) {
        const auto bit = key & filter_mask;
        filter[bit / 64] |= Word(1) << (bit % 64);
    }
    static bool marked(const std::vector<Word>& filter, Word key) {
        const auto bit = key & filter_mask;
        return (filter[bit / 64] >> (bit % 64)) & 1;
    }

public:
    std::uint64_t probes = 0;

    PairTable(const Rows& a, const Rows& b, bool even_only)
        : first(select_rows(a, {}, even_only)), second(select_rows(b, {}, even_only)),
          lower_filter((filter_mask + 1) / 64), upper_filter((filter_mask + 1) / 64),
          prefix((1U << prefix_bits) + 1) {
        if (first.size() > std::numeric_limits<std::uint32_t>::max() / second.size())
            throw std::runtime_error("Pair table too large");
        keys.reserve(first.size() * second.size());
        for (std::uint32_t i = 0; i < first.size(); ++i) {
            for (std::uint32_t j = 0; j < second.size(); ++j) {
                const Word low = first[i].low ^ second[j].low;
                keys.push_back({low, i, j});
                mark(lower_filter, low);
                mark(upper_filter, low >> 32);
            }
        }
        std::sort(keys.begin(), keys.end(),
                  [](const Entry& x, const Entry& y) { return x.low < y.low; });
        // A prefix gives the exact interval of sorted keys to inspect.
        std::uint32_t pos = 0;
        for (std::uint32_t k = 0; k < (1U << prefix_bits); ++k) {
            prefix[k] = pos;
            while (pos < keys.size() && keys[pos].low >> (64 - prefix_bits) == k) ++pos;
        }
        prefix.back() = pos;
    }

    void verify(const Rows& a, const Rows& b, const Row& target, Pair pair) {
        probes += std::uint64_t(a.size()) * b.size();
        for (const auto& u : a) {
            const Word low_u = u.low ^ target.low, high_u = u.high ^ target.high;
            for (const auto& v : b) {
                const Word low = low_u ^ v.low;
                // A missing bit rules out equality. Each possible match below
                // is checked on all 128 bits and both component restrictions.
                if (!marked(lower_filter, low) || !marked(upper_filter, low >> 32)) continue;
                const auto k = low >> (64 - prefix_bits);
                for (auto i = prefix[k]; i < prefix[k + 1]; ++i) {
                    const auto& entry = keys[i];
                    if (entry.low != low) continue;
                    const auto& r = first[entry.i];
                    const auto& s = second[entry.j];
                    if (!r.index && !s.index && !u.index && !v.index && !target.index) continue;
                    if ((r.high ^ s.high) != (high_u ^ v.high)) continue;
                    if (pair.first && (!r.fits(pair) || !s.fits(pair))) continue;
                    throw Dependence("component indices " + std::to_string(r.index) + "," +
                        std::to_string(s.index) + "," + std::to_string(u.index) + "," +
                        std::to_string(v.index) + "; fixed index " + std::to_string(target.index));
                }
            }
        }
    }
};

void verify_case(const std::string& role, const Groups& groups, const std::vector<Pair>& pairs) {
    const bool even = role == "even";
    PairTable table(groups.at(role == "41" ? 47 : 41),
                    groups.at(role == "41" || role == "47" ? 61 : 47), even);
    std::size_t pinned_pairs = 0, pinned_rows = 0;
    std::set<Prime> checked_zero;
    for (const auto& pair : pairs) {
        const auto [x, y] = pair;
        try {
            if (even) {
                table.verify(select_rows(groups.at(x), pair, true),
                             select_rows(groups.at(y), pair, true), empty, pair);
                continue;
            }
            const auto pin = role == "41" ? 41 : role == "47" ? 47 : role == "x" ? x : y;
            Rows odd;
            for (const auto& row : groups.at(pin))
                if (row.odd() && row.fits(pair)) odd.push_back(row);
            if (odd.empty()) continue;
            ++pinned_pairs;
            pinned_rows += odd.size();

            const bool outside = role == "x" || role == "y";
            const auto base_a = outside ? 61 : x;
            const auto base_b = role == "y" ? x : y;
            auto a = select_rows(groups.at(base_a), pair);
            auto b = select_rows(groups.at(base_b), pair);
            // Target zero tests relations omitting the fixed odd row. When
            // x or y is fixed, the other four sources depend on base_b alone
            // if we include every compatible choice of the other outside prime.
            if (!outside) {
                table.verify(a, b, empty, pair);
            } else if (checked_zero.insert(base_b).second) {
                table.verify(select_rows(groups.at(base_a), {}),
                             select_rows(groups.at(base_b), {}), empty, {});
            }
            for (const auto& row : odd) table.verify(a, b, row, pair);
        } catch (const Dependence& e) {
            throw Dependence("Dependent selection in case " + role + " at pair " +
                             std::to_string(x) + "," + std::to_string(y) + ": " + e.what());
        }
    }
    std::cout << role << ' ' << pinned_pairs << ' ' << pinned_rows << ' ' << table.probes << std::endl;
}

int main(int argc, char** argv) {
    if (argc != 3) {
        std::cerr << "Usage: five_character_pairs PAIRS ROWS\n";
        return 2;
    }
    try {
        const auto pairs = read_pairs(argv[1]);
        const auto rows = read_rows(argv[2], pairs);
        for (const auto role : {"even", "41", "47", "x", "y"}) verify_case(role, rows, pairs);
    } catch (const Dependence& e) {
        std::cerr << e.what() << '\n';
        return 1;
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 2;
    }
}
