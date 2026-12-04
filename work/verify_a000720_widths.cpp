#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int max_width = 3158;
constexpr int diameter_count = 342;

std::vector<int> prime_counts() {
    std::vector<bool> prime(max_width + 1, true);
    prime[0] = prime[1] = false;
    for (int i = 2; i * i <= max_width; ++i) {
        if (prime[i]) {
            for (int j = i*i; j <= max_width; j += i) prime[j] = false;
        }
    }
    std::vector<int> counts(max_width + 1);
    for (int i = 1; i <= max_width; ++i) counts[i] = counts[i-1] + prime[i];
    return counts;
}

std::vector<int> minimum_spans(int wheel, const std::array<int, diameter_count + 1>& diameter,
                               int maximum_count) {
    std::vector<int> round_up(wheel);
    int gap = 0;
    for (int r = wheel - 1; r >= 0; --r) {
        gap = std::gcd(r, wheel) == 1 ? 0 : gap + 1;
        round_up[r] = gap;
    }
    std::vector<int> span(maximum_count + 1, 1'000'000);
    std::vector<int> lower(maximum_count + 1);
    for (int r = 1; r < wheel; ++r) {
        if (round_up[r] != 0) continue;
        lower[1] = r;
        for (int j = 2; j <= maximum_count; ++j) {
            int bound = 0;
            for (int k = 2; k <= std::min(j, diameter_count); ++k) {
                bound = std::max(bound, lower[j-k+1] + diameter[k]);
            }
            lower[j] = bound + round_up[bound % wheel];
            span[j] = std::min(span[j], lower[j] - r);
        }
    }
    return span;
}

int main() {
    std::array<int, diameter_count + 1> diameter{};
    for (int k = 1; k <= diameter_count; ++k) {
        int index = 0;
        if (!(std::cin >> index >> diameter[k]) || index != k) {
            throw std::runtime_error("expected ordered H(1) through H(342)");
        }
    }
    const auto pi = prime_counts();
    for (const int wheel : {30, 210, 2310, 30030}) {
        const auto span = minimum_spans(wheel, diameter, pi.back() + 1);
        int first_unresolved = max_width + 1;
        int excluded = 0;
        std::vector<int> later_exclusions;
        for (int w = 2; w <= max_width; ++w) {
            if (span[pi[w]+1] >= w) {
                ++excluded;
                if (first_unresolved < w) later_exclusions.push_back(w);
            } else {
                first_unresolved = std::min(first_unresolved, w);
            }
        }
        std::cout << "wheel " << wheel << ": first unresolved width " << first_unresolved
                  << ", excluded " << excluded << " of " << max_width - 1
                  << ", span for 351 = " << span[351] << '\n';
        if (wheel == 30030) {
            std::cout << "later exclusions:";
            for (int w : later_exclusions) std::cout << ' ' << w;
            std::cout << '\n';
        }
    }
}
