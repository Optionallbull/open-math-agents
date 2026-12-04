#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const std::int64_t bound = argc == 2 ? std::stoll(argv[1]) : 1000000000;
    if (bound < 2 || bound > 10000000000LL) return 2;
    // At most 1 + (bound - 1) / 2 primes are <= bound, including 2.
    const std::int64_t sieve_limit = bound + 1 + (bound - 1) / 2;
    std::vector<bool> composite(sieve_limit / 2 + 1);
    for (std::int64_t p = 3; p * p <= sieve_limit; p += 2) {
        if (composite[p / 2]) continue;
        for (std::int64_t n = p * p; n <= sieve_limit; n += 2 * p) composite[n / 2] = true;
    }
    auto is_prime = [&](std::int64_t n) {
        return n == 2 || (n >= 3 && n % 2 == 1 && !composite[n / 2]);
    };

    std::int64_t index = 1;
    std::int64_t prime_terms = 1; // p_1 + 1 = 3.
    std::int64_t last_prime_term_index = 1;
    std::int64_t last_prime_term = 3;
    std::int64_t record = 0;
    for (std::int64_t p = 3; p <= bound; p += 2) {
        if (!is_prime(p)) continue;
        ++index;
        if (!is_prime(p + index)) continue;
        ++prime_terms;
        const auto length = index - last_prime_term_index - 1;
        if (length > record) {
            record = length;
            std::cout << "length=" << length << " first=" << last_prime_term_index + 1
                      << " last=" << index - 1 << " bounding prime terms="
                      << last_prime_term << ',' << p + index << '\n';
        }
        last_prime_term_index = index;
        last_prime_term = p + index;
    }
    std::cout << "terms=" << index << ", prime terms=" << prime_terms
              << ", longest completed run=" << record
              << ", trailing composites=" << index - last_prime_term_index << '\n';
}
