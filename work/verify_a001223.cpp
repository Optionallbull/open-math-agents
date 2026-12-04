#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

constexpr int prime_limit = 100'000'000;
constexpr int ratio_limit = 32;
constexpr int separation_limit = 512;

int main() {
    std::vector<bool> prime(prime_limit + 1, true);
    prime[0] = prime[1] = false;
    for (int p = 2; p*p <= prime_limit; ++p) {
        if (prime[p]) {
            for (int i = p*p; i <= prime_limit; i += p) prime[i] = false;
        }
    }
    std::vector<int> primes;
    for (int p = 2; p <= prime_limit; ++p) {
        if (prime[p]) primes.push_back(p);
    }
    std::vector<int> gaps(primes.size() - 1);
    for (std::size_t k = 0; k < gaps.size(); ++k) gaps[k] = primes[k+1] - primes[k];
    const int stride = 1 + *std::max_element(gaps.begin(), gaps.end());
    const int ratio_stride = ratio_limit + 1;
    std::vector<int> ratio(stride * stride, -1);
    int targets = 0;
    for (int x = 1; x <= ratio_limit; ++x) {
        for (int y = 1; y <= ratio_limit; ++y) targets += std::gcd(x, y) == 1;
    }
    for (int a = 1; a < stride; ++a) {
        for (int b = 1; b < stride; ++b) {
            const int g = std::gcd(a,b);
            const int x = a/g, y = b/g;
            if (x <= ratio_limit && y <= ratio_limit) ratio[a*stride+b] = x*ratio_stride+y;
        }
    }

    int total_witnesses = 0, worst_x = 0, worst_y = 0, worst_separation = 0;
    int complete_limit = ratio_limit;
    int missing_adjacent = 0;
    std::size_t last_index = 0;
    for (int j = 1; j <= separation_limit; ++j) {
        std::vector<int> earliest(ratio_stride * ratio_stride, -1);
        int remaining = targets;
        for (std::size_t k = 0; k+j < gaps.size() && remaining > 0; ++k) {
            const int id = ratio[gaps[k]*stride+gaps[k+j]];
            if (id >= 0 && earliest[id] < 0) {
                const int x = id / ratio_stride, y = id % ratio_stride;
                if (x*gaps[k+j] != y*gaps[k]) return 2;
                earliest[id] = static_cast<int>(k);
                if (k+j+1 > last_index) {
                    last_index = k+j+1;
                    worst_x = x;
                    worst_y = y;
                    worst_separation = j;
                }
                --remaining;
                ++total_witnesses;
            }
        }
        if (j == 1) missing_adjacent = remaining;
        for (int x = 1; x <= complete_limit; ++x) {
            for (int y = 1; y <= complete_limit; ++y) {
                if (std::gcd(x, y) == 1 && earliest[x*ratio_stride+y] < 0) {
                    complete_limit = std::min(complete_limit, std::max(x,y) - 1);
                }
            }
        }
    }
    std::cout << total_witnesses << " of " << targets*separation_limit << " reduced ratio-lag pairs\n"
              << "missing at lag one: " << missing_adjacent << '\n'
              << "complete rectangle: x,y <= " << complete_limit
              << ", 1 <= lag <= " << separation_limit << '\n'
              << "largest right endpoint: " << primes[last_index] << ", lag " << worst_separation
              << ", ratio " << worst_x << '/' << worst_y << '\n';
}
