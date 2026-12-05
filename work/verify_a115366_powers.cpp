#include <cstdint>
#include <iostream>
#include <vector>

using Wide = unsigned __int128;
using Integer = std::uint64_t;

constexpr Integer limit = 1'000'000'000'000'000'000;
constexpr Wide polynomial_limit = Wide{limit} * limit + 3 * Wide{limit} + 1;

static bool power_at_most(Integer base, unsigned exponent) {
    Wide power = 1;
    for (unsigned i = 0; i < exponent; ++i) {
        if (power > polynomial_limit / base) {
            return false;
        }
        power *= base;
    }
    return true;
}

static Integer largest_base(unsigned exponent) {
    Integer lo = 2, hi = 100'000'000;
    while (hi - lo > 1) {
        const Integer mid = (lo + hi) / 2;
        if (power_at_most(mid, exponent)) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

static bool is_prime_exponent(unsigned exponent) {
    for (unsigned d = 2; d * d <= exponent; ++d) {
        if (exponent % d == 0) {
            return false;
        }
    }
    return true;
}

static std::vector<bool> allowed_bases(unsigned modulus, unsigned exponent) {
    std::vector<bool> squares(modulus), allowed(modulus);
    for (unsigned r = 0; r < modulus; ++r) {
        squares[r * r % modulus] = true;
    }
    for (unsigned r = 0; r < modulus; ++r) {
        unsigned power = 1;
        for (unsigned i = 0; i < exponent; ++i) {
            power = power * r % modulus;
        }
        allowed[r] = squares[(4 * power + 5) % modulus];
    }
    return allowed;
}

static Integer square_root(Wide value) {
    Integer lo = 0, hi = 2 * limit + 4;
    while (hi - lo > 1) {
        const Integer mid = (lo + hi) / 2;
        if (Wide{mid} * mid <= value) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    return lo;
}

int main() {
    Integer tested_bases = 0, square_tests = 0;
    for (unsigned exponent = 5; power_at_most(3, exponent); exponent += 2) {
        if (!is_prime_exponent(exponent)) {
            continue;
        }
        const Integer last = largest_base(exponent);
        const auto mod64 = allowed_bases(64, exponent);
        const auto mod63 = allowed_bases(63, exponent);
        const auto mod65 = allowed_bases(65, exponent);
        const auto mod11 = allowed_bases(11, exponent);
        const auto mod17 = allowed_bases(17, exponent);
        for (Integer base = 3; base <= last; base += 2) {
            ++tested_bases;
            if (!mod64[base % 64] || !mod63[base % 63] || !mod65[base % 65]
                || !mod11[base % 11] || !mod17[base % 17]) {
                continue;
            }
            Wide power = 1;
            for (unsigned i = 0; i < exponent; ++i) {
                power *= base;
            }
            const Wide discriminant = 4 * power + 5;
            ++square_tests;
            const Integer root = square_root(discriminant);
            if (Wide{root} * root == discriminant) {
                std::cout << "Perfect power: k=" << (root - 3) / 2
                          << ", base=" << base << ", exponent=" << exponent << '\n';
                return 1;
            }
        }
    }
    std::cout << "Odd bases examined: " << tested_bases
              << ", exact square tests: " << square_tests << '\n';
}
