#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const std::uint64_t requested = argc == 2 ? std::stoull(argv[1]) : 1000000000;
    if (requested < 3 || requested > 1000000000) return 2;
    const int bound = requested;
    std::vector<bool> composite(bound / 2 + 1);
    for (int p = 3; p * p <= bound; p += 2) {
        if (composite[p / 2]) continue;
        for (int n = p * p; n <= bound; n += 2 * p) composite[n / 2] = true;
    }
    auto is_prime = [&](int p) {
        return p >= 3 && p <= bound && p % 2 == 1 && !composite[p / 2];
    };

    constexpr int deficit_limit = 8192;
    int largest_first_missing = 0;
    int first_prime_at_largest = 0;
    int unresolved = 0;
    auto check = [&](int p) {
        const int max_offset = (p - 3) / 2;
        for (int d = 0; d <= std::min(p - 3, deficit_limit); ++d) {
            bool covered = false;
            for (int j = std::max(0, d - max_offset); j <= d / 2; ++j) {
                if (is_prime(p - 2 * j) && is_prime(p - 2 * (d - j))) {
                    covered = true;
                    break;
                }
            }
            if (!covered) {
                if (d > largest_first_missing) {
                    largest_first_missing = d;
                    first_prime_at_largest = p;
                }
                return;
            }
        }
        if (p - 3 <= deficit_limit) {
            std::cout << "Attains top at p=" << p << '\n';
        } else {
            ++unresolved;
            std::cerr << "First " << deficit_limit + 1 << " deficits covered at p=" << p << '\n';
        }
    };

    for (int p = 3; p <= std::min(25, bound); p += 2) {
        if (is_prime(p)) check(p);
    }
    int filtered = 0;
    // Deficits 1, 3, 5 and 11 force all five primes for p > 25.
    for (int p = 49; p <= bound; p += 30) {
        if (is_prime(p) && is_prime(p - 2) && is_prime(p - 6) &&
            is_prime(p - 8) && is_prime(p - 20)) {
            ++filtered;
            check(p);
        }
    }
    std::cout << "Bound=" << bound << ", retained large endpoints=" << filtered
              << ", largest first missing deficit among tested endpoints=" << largest_first_missing
              << " at p=" << first_prime_at_largest << ", unresolved=" << unresolved << '\n';
    return unresolved != 0;
}
