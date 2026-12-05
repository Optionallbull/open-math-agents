// OEIS A335898 exact recurrence, using one byte per value.
// Reproduce the certified occurrence counts with:
//   g++ -O3 -std=c++17 work/oeis-a335898-occurrences.cpp -o /tmp/a335898
//   /tmp/a335898 28 > /tmp/a335898.csv
//   python3 work/oeis-a335898-certify.py /tmp/a335898.csv
// The companion script documents the proof that values 1 through 95
// never occur after the computed prefix. The full conjecture remains open.

#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Occurrences {
    std::uint32_t first = 0;
    std::uint32_t last = 0;
    std::uint64_t count = 0;

    void add(std::uint32_t index) {
        if (count == 0) first = index;
        last = index;
        ++count;
    }
};

int main(int argc, char** argv) {
    unsigned exponent = argc > 1 ? std::strtoul(argv[1], nullptr, 10) : 28;
    if (exponent < 16 || exponent > 30) return 2;
    const std::uint32_t limit = std::uint32_t{1} << exponent;
    std::vector<std::uint8_t> values(limit + 1);
    values[1] = values[2] = 1;

    std::array<Occurrences, 256> stats{};
    std::array<Occurrences, 256> base{};
    stats[1].add(1);
    stats[1].add(2);
    for (std::uint32_t n = 3; n <= limit; ++n) {
        const auto left = (n - 1) / values[n - 1];
        const auto right = (n - 2) / values[n - 2];
        const unsigned value = static_cast<unsigned>(values[left]) + values[right];
        if (value == 0 || value >= stats.size()) {
            std::cerr << "Term outside byte range at index " << n << '\n';
            return 1;
        }
        values[n] = static_cast<std::uint8_t>(value);
        stats[value].add(n);
        if (1024 <= n && n < 65536) base[value].add(n);
    }

    std::cout << "value,first,last,count,base_first,base_last\n";
    for (unsigned value = 1; value < stats.size(); ++value) {
        const auto& s = stats[value];
        const auto& b = base[value];
        std::cout << value << ',' << s.first << ',' << s.last << ',' << s.count
                  << ',' << b.first << ',' << b.last << '\n';
    }
}
