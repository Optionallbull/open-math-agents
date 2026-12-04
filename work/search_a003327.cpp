#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using UInt = std::uint64_t;
using Roots = std::array<unsigned, 4>;

constexpr UInt cutoff = 7373170279850;
constexpr unsigned root_bits = 15;
constexpr unsigned root_mask = (1U << root_bits) - 1;

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "usage: search_a003327 COUNT (1 through 1000000)\n";
        return 2;
    }
    UInt count = 0;
    const std::string_view argument(argv[1]);
    const auto [end, ec] =
        std::from_chars(argument.data(), argument.data() + argument.size(), count);
    if (ec != std::errc{} || end != argument.data() + argument.size() ||
        count == 0 || count > 1000000) {
        std::cerr << "COUNT must be an integer from 1 through 1000000\n";
        return 2;
    }
    const UInt low = cutoff + 1;
    const UInt high = cutoff + count;
    std::vector<UInt> cubes{0};
    for (UInt root = 1; root * root * root <= high - 3; ++root) {
        cubes.push_back(root * root * root);
    }
    // A packed pair holds its sum and first root. The second cube is their difference.
    if (cubes.size() > (1U << root_bits) || high > (UINT64_MAX >> root_bits)) {
        return 2;
    }
    std::vector<UInt> pairs;
    const auto roots = cubes.size() - 1;
    pairs.reserve(roots * (roots + 1) / 2);
    for (unsigned a = 1; a < cubes.size(); ++a) {
        const auto limit = std::upper_bound(cubes.begin() + a, cubes.end(),
                                            high - 2 - cubes[a]);
        for (auto it = cubes.begin() + a; it != limit; ++it) {
            pairs.push_back(((cubes[a] + *it) << root_bits) | a);
        }
    }
    std::sort(pairs.begin(), pairs.end());
    const auto sum = [](UInt pair) { return pair >> root_bits; };
    const auto recover = [&](UInt pair) {
        const unsigned a = pair & root_mask;
        const auto cube = sum(pair) - cubes[a];
        const auto b = std::lower_bound(cubes.begin() + a, cubes.end(), cube);
        return std::array<unsigned, 2>{a, static_cast<unsigned>(b - cubes.begin())};
    };

    std::vector<Roots> witnesses(count);
    UInt missing = count;
    std::size_t first = pairs.size();
    std::size_t last = pairs.size();
    for (std::size_t i = 0; i < pairs.size() && missing > 0; ++i) {
        const UInt left = sum(pairs[i]);
        if (2 * left > high) break;
        while (last > i && left + sum(pairs[last - 1]) > high) --last;
        if (last <= i) break;
        first = std::min(first, last);
        while (first > i && left + sum(pairs[first - 1]) >= low) --first;
        for (std::size_t j = std::max(first, i); j < last; ++j) {
            const UInt n = left + sum(pairs[j]);
            Roots& witness = witnesses[n - low];
            if (witness[0] != 0) continue;
            const auto [a, b] = recover(pairs[i]);
            const auto [c, d] = recover(pairs[j]);
            witness = {a, b, c, d};
            --missing;
        }
    }

    for (UInt offset = 0; offset < count; ++offset) {
        const auto [a, b, c, d] = witnesses[offset];
        if (a == 0) {
            std::cerr << "no representation: " << low + offset << '\n';
            continue;
        }
        std::cout << low + offset << ' ' << a << ' ' << b << ' ' << c << ' ' << d << '\n';
    }
    std::cerr << pairs.size() << " pairs, " << count - missing << '/' << count << " represented\n";
    return missing == 0 ? 0 : 1;
}
