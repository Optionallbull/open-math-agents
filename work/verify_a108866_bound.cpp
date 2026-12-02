// Exact prime-cube sieve for A108866.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;

static U64 multiply(U64 a, U64 b, U64 modulus) {
    return static_cast<__uint128_t>(a) * b % modulus;
}

static U64 modular_power(U64 base, U64 exponent, U64 modulus) {
    U64 value = 1;
    while (exponent != 0) {
        if (exponent % 2) value = multiply(value, base, modulus);
        exponent /= 2;
        if (exponent != 0) base = multiply(base, base, modulus);
    }
    return value;
}

static unsigned unit(unsigned value, unsigned prime) {
    while (value % prime == 0) value /= prime;
    return value;
}

static bool excludes_seven_powers() {
    constexpr U64 modulus = 16807;  // 7^5
    constexpr U64 inverse_exponent = modulus - modulus / 7 - 1;
    U64 total = 0, power = 1;
    for (unsigned j = 1; j <= 49; ++j) {
        power = 2 * power % modulus;
        const unsigned denominator = unit(j, 7);
        const U64 weight = 49 * denominator / j;
        const U64 inverse = modular_power(denominator, inverse_exponent, modulus);
        total = (total + multiply(weight * power, inverse, modulus)) % modulus;
    }
    const U64 residue = (total + modulus - 2) % modulus;
    return residue != 0 && residue % 2401 == 0;  // v_7(49 R(49)) = 4
}

static bool excludes_prime_powers(unsigned prime) {
    if (prime == 7) return excludes_seven_powers();
    const U64 cube = U64(prime) * prime * prime;
    const U64 inverse_exponent = cube - cube / prime - 1;
    U64 total = 0, power = 1;
    for (unsigned j = 1; j < prime; ++j) {
        power = 2 * power % cube;
        const U64 inverse = modular_power(j, inverse_exponent, cube);
        total = (total + multiply(power, inverse, cube)) % cube;
    }
    const U64 fourth_power = cube * prime;
    const U64 residue =
        (modular_power(2, prime, fourth_power) + fourth_power - 2 + prime * total) %
        fourth_power;
    return residue != 0 && residue % cube == 0;
}

static void sieve_prime(unsigned prime, unsigned limit, std::vector<bool>& excluded) {
    const unsigned cap = limit / prime;
    U64 scale = 1;
    while (scale * prime <= cap) scale *= prime;
    const U64 modulus = scale * prime * prime * prime;

    // Invert all p-free parts using a prefix product and a single inverse.
    std::vector<U64> inverses(cap + 1, 1);
    for (unsigned k = 1; k <= cap; ++k)
        inverses[k] = multiply(inverses[k - 1], unit(k, prime), modulus);
    U64 inverse_product = modular_power(inverses[cap], modulus - modulus / prime - 1, modulus);
    for (unsigned k = cap; k > 0; --k) {
        inverses[k] = multiply(inverse_product, inverses[k - 1], modulus);
        inverse_product = multiply(inverse_product, unit(k, prime), modulus);
    }

    U64 total = 0, power = 1;
    for (unsigned k = 1; k <= cap; ++k) {
        const U64 weight = scale * unit(k, prime) / k;
        const U64 scaled_inverse = multiply(weight, inverses[k], modulus);
        power = 2 * power % modulus;
        total = (total + multiply(power, scaled_inverse, modulus)) % modulus;
        if (k <= 1 || k % 2 == 0 || k % 3 == 0 || k % prime == 0) continue;
        if (total == 2 * scaled_inverse % modulus) continue;
        for (U64 n = U64(k) * prime; n <= limit; n *= prime)
            excluded[n] = true;
    }
}

int main(int argc, char** argv) {
    if (argc > 2) return 2;
    const auto argument = argc == 2 ? std::stoull(argv[1]) : 100'000'000ULL;
    if (argument < 4 || argument > 100'000'000)
        throw std::invalid_argument("limit must lie in [4, 100000000]");
    const unsigned limit = argument;
    std::vector<bool> composite(limit + 1), prime_power(limit + 1), excluded(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned p = 2; p * p <= limit; ++p) {
        if (composite[p]) continue;
        for (unsigned n = p * p; n <= limit; n += p) composite[n] = true;
        if (p < 5) continue;
        primes.push_back(p);
        for (U64 n = U64(p) * p; n <= limit; n *= p) prime_power[n] = true;
    }

    for (unsigned p : primes) sieve_prime(p, limit, excluded);
    unsigned mixed = 0, remaining = 0, powers = 0;
    for (unsigned p : primes) {
        if (!excludes_prime_powers(p)) {
            std::cerr << "Prime-power valuation inconclusive at p=" << p << '\n';
            return 1;
        }
        for (U64 n = U64(p) * p; n <= limit; n *= p) ++powers;
    }
    for (unsigned n = 5; n <= limit; n += 2) {
        if (n % 3 == 0 || !composite[n] || prime_power[n]) continue;
        ++mixed;
        if (excluded[n]) continue;
        ++remaining;
        std::cout << "Surviving mixed composite: " << n << std::endl;
    }
    std::cout << "Mixed composites coprime to six: " << mixed << '\n';
    std::cout << "Prime-power bases checked: " << primes.size() << '\n';
    std::cout << "Prime powers coprime to six: " << powers << '\n';
    std::cout << "Survivors: " << remaining << '\n';
    return remaining ? 1 : 0;
}
