#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

#include <gmpxx.h>

int main(int argc, char** argv) {
    bool smooth_exponents = false;
    bool extension = false;
    for (int i = 1; i < argc; ++i) {
        const std::string_view arg(argv[i]);
        if (arg == "--smooth") {
            smooth_exponents = true;
        } else if (arg == "--extend") {
            extension = true;
        } else {
            std::cerr << "Usage: verify-a113609 [--smooth] [--extend]\n";
            return 2;
        }
    }
    mpz_class lower, upper;
    mpz_ui_pow_ui(lower.get_mpz_t(), 10, extension ? 56 : 45);
    mpz_ui_pow_ui(upper.get_mpz_t(), 10, extension ? 61 : 56);
    const mpz_class cap = upper + 2;
    mpz_class root;
    const unsigned long min_exponent = smooth_exponents ? 9 : 7;
    mpz_root(root.get_mpz_t(), cap.get_mpz_t(), min_exponent);
    const auto max_base = root.get_ui();

    // Odd-only Eratosthenes sieve. The root calculation bounds every base.
    std::vector<bool> composite(max_base / 2 + 1);
    for (unsigned long p = 3; p <= max_base / p; p += 2) {
        if (composite[p / 2]) {
            continue;
        }
        for (unsigned long multiple = p * p; multiple <= max_base; multiple += 2 * p) {
            composite[multiple / 2] = true;
        }
    }

    mpz_class power, neighbor;
    std::uint64_t power_count = 0;
    std::uint64_t neighbor_count = 0;
    const auto max_exponent = mpz_sizeinbase(cap.get_mpz_t(), 2);
    for (unsigned long exponent = min_exponent; exponent <= max_exponent; exponent += 2) {
        auto remaining = exponent;
        while (remaining % 3 == 0) {
            remaining /= 3;
        }
        while (remaining % 5 == 0) {
            remaining /= 5;
        }
        const bool is_smooth = remaining == 1;
        if (is_smooth != smooth_exponents) {
            continue;
        }

        mpz_root(root.get_mpz_t(), lower.get_mpz_t(), exponent);
        auto first = std::max(3UL, root.get_ui() + 1);
        if (first % 2 == 0) {
            ++first;
        }
        mpz_root(root.get_mpz_t(), cap.get_mpz_t(), exponent);
        const auto last = root.get_ui();
        for (auto p = first; p <= last; p += 2) {
            if (composite[p / 2]) {
                continue;
            }
            mpz_ui_pow_ui(power.get_mpz_t(), p, exponent);
            ++power_count;

            neighbor = power + 2;
            if (power <= upper) {
                ++neighbor_count;
                if (mpz_perfect_power_p(neighbor.get_mpz_t())) {
                    std::cerr << "Perfect-power neighbor " << power << ' ' << neighbor << '\n';
                    return 1;
                }
            }
            neighbor = power - 2;
            if (neighbor > lower) {
                ++neighbor_count;
                if (mpz_perfect_power_p(neighbor.get_mpz_t())) {
                    std::cerr << "Perfect-power neighbor " << neighbor << ' ' << power << '\n';
                    return 1;
                }
            }
        }
    }
    std::cout << "Interval: " << lower << " < q <= " << upper << '\n';
    std::cout << "Exponent class: "
              << (smooth_exponents ? "only prime factors 3 and 5" : "a prime factor >= 7")
              << '\n';
    std::cout << "Prime powers examined: " << power_count << '\n';
    std::cout << "Neighbors tested: " << neighbor_count << '\n';
    std::cout << "Perfect-power neighbors found: 0\n";
}
