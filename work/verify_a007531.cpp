#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

bool is_prime(uint32_t n) {
    if (n % 2 == 0) return n == 2;
    if (n < 2) return false;
    for (uint32_t divisor = 3; uint64_t(divisor) * divisor <= n; divisor += 2) {
        if (n % divisor == 0) return false;
    }
    return true;
}

uint32_t add_mod(uint32_t a, uint32_t b, uint32_t modulus) {
    const uint32_t sum = a + b;
    return sum < modulus ? sum : sum - modulus;
}

std::vector<uint8_t> cubic_image(uint32_t prime) {
    std::vector<uint8_t> image(prime);
    uint32_t value = 0;
    uint32_t first_difference = 0;
    uint32_t second_difference = 6;
    for (uint32_t x = 0; x <= prime / 2; ++x) {
        image[value] = 1;
        if (value != 0) image[prime - value] = 1;
        value = add_mod(value, first_difference, prime);
        first_difference = add_mod(first_difference, second_difference, prime);
        second_difference = add_mod(second_difference, 6, prime);
    }
    return image;
}

int main(int argc, char** argv) {
    const unsigned long requested = argc == 2 ? std::stoul(argv[1]) : 25000000;
    if (requested < 7 || requested > 100000000) return 2;
    const uint32_t limit = requested;
    std::vector<uint32_t> survivors(limit - 6);
    std::iota(survivors.begin(), survivors.end(), 7);

    uint32_t prime = limit;
    for (int pass = 1; pass <= 64 && !survivors.empty(); ++pass) {
        do { ++prime; } while (!is_prime(prime));
        const auto image = cubic_image(prime);
        size_t seen = 0;
        size_t kept = 0;
        uint64_t factorial = 1;
        for (uint32_t k = 2; seen < survivors.size(); ++k) {
            factorial = factorial * k % prime;
            if (k == survivors[seen]) {
                ++seen;
                if (image[factorial]) survivors[kept++] = k;
            }
        }
        survivors.resize(kept);
        std::cout << "modulus " << prime << ": " << kept << " surviving indices\n";
    }
    if (survivors.empty()) {
        std::cout << "Excluded every 7 <= k <= " << limit << '\n';
        return 0;
    }
    std::cerr << survivors.size() << " indices remain unresolved\n";
    return 1;
}
