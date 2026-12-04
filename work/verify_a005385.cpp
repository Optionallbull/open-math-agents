#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using i64 = std::int64_t;
using i128 = __int128_t;

std::vector<i64> sieve_primes(i64 bound) {
    std::vector<i64> primes;
    for (i64 candidate = 3; candidate * candidate <= bound; candidate += 2) {
        bool prime = true;
        for (i64 p : primes) {
            if (p * p > candidate) break;
            if (candidate % p == 0) {
                prime = false;
                break;
            }
        }
        if (prime) primes.push_back(candidate);
    }
    return primes;
}

int main(int argc, char** argv) {
    const i64 bound = argc == 2 ? std::stoll(argv[1]) : 5000000000;
    if (bound < 24 || bound > 10000000000) return 2;

    constexpr i64 block_size = 1 << 18;
    std::vector<std::uint8_t> composite(block_size);
    const auto primes = sieve_primes(2 * bound);
    const i64 last_index = (2 * bound - 4) / 4;
    i64 previous = 5;
    i64 count = 1;
    i64 max_numerator = 0;
    i64 max_denominator = 1;
    for (i64 lo = 1; lo <= last_index; lo += block_size) {
        const i64 hi = std::min(last_index, lo + block_size - 1);
        std::fill_n(composite.begin(), hi - lo + 1, 0);
        auto mark = [&](i64 prime, i64 residue, i64 threshold) {
            i64 start = std::max(lo, threshold);
            const i64 remainder = (start - residue) % prime;
            if (remainder != 0) start += prime - remainder;
            for (i64 i = start; i <= hi; i += prime) composite[i - lo] = 1;
        };
        for (i64 prime : primes) {
            const i64 square = prime * prime;
            if (square > 4 * hi + 3) break;
            // A candidate is safe precisely when 2*i+1 and 4*i+3 are prime.
            mark(prime, (prime - 1) / 2, (square - 1) / 2);
            const i64 first_multiple = prime % 4 == 3 ? prime : 3 * prime;
            mark(prime, (first_multiple - 3) / 4, square / 4);
        }
        for (i64 i = lo; i <= hi; ++i) {
            if (composite[i - lo]) continue;
            const i64 safe = 4 * i + 3;
            ++count;
            const i64 first_n = std::max<i64>(24, previous);
            if (first_n < safe && safe >= 2 * first_n) {
                std::cerr << "Failure at n=" << first_n << ", next safe prime=" << safe << '\n';
                return 1;
            }
            if (previous >= 24 && i128(safe) * max_denominator > i128(max_numerator) * previous) {
                max_numerator = safe;
                max_denominator = previous;
            }
            if (safe > bound) {
                std::cout << "Checked every 24 <= n <= " << bound
                          << "; first safe prime above bound=" << safe
                          << "; safe primes up to it=" << count
                          << "; largest ratio above previous=24: "
                          << max_numerator << '/' << max_denominator << '\n';
                return 0;
            }
            previous = safe;
        }
    }
    std::cerr << "No safe prime strictly between " << bound << " and " << 2 * bound << '\n';
    return 1;
}
