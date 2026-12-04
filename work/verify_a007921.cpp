#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr Word full = ~Word{0};

Word slice(const std::vector<Word>& bits, std::size_t start) {
    const std::size_t word = start / 64;
    const unsigned shift = start % 64;
    if (shift == 0) return bits[word];
    return (bits[word] >> shift) | (bits[word + 1] << (64 - shift));
}

int main(int argc, char** argv) {
    const std::uint64_t limit = argc == 2 ? std::stoull(argv[1]) : 1000000000;
    if (limit < 2 || limit > 1000000000) return 2;
    constexpr std::uint64_t witness_limit = 10000;
    const std::uint64_t sieve_limit = limit + witness_limit;
    std::vector<Word> bits((sieve_limit / 2) / 64 + 2, full);
    bits[0] &= ~Word{1}; // 1 is not prime.
    auto prime = [&](std::uint64_t p) { return (bits[(p / 2) / 64] >> ((p / 2) % 64)) & 1; };
    for (std::uint64_t p = 3; p * p <= sieve_limit; p += 2) {
        if (!prime(p)) continue;
        for (std::uint64_t n = p * p; n <= sieve_limit; n += 2 * p) {
            bits[(n / 2) / 64] &= ~(Word{1} << ((n / 2) % 64));
        }
    }
    std::vector<std::uint64_t> small_primes;
    for (std::uint64_t p = 3; p <= witness_limit; p += 2) {
        if (prime(p)) small_primes.push_back(p);
    }

    std::uint64_t largest_needed = 0;
    std::uint64_t first_gap = 0;
    for (std::uint64_t i = 1; i <= limit / 2; i += 64) {
        const unsigned count = std::min<std::uint64_t>(64, limit / 2 - i + 1);
        const Word wanted = count == 64 ? full : (Word{1} << count) - 1;
        Word covered = 0;
        for (std::uint64_t p : small_primes) {
            const Word missing = wanted & ~covered;
            covered |= slice(bits, i + p / 2);
            if ((covered & wanted) != wanted) continue;
            if (p > largest_needed) {
                largest_needed = p;
                first_gap = 2 * (i + __builtin_ctzll(missing));
            }
            break;
        }
        if ((covered & wanted) != wanted) {
            std::cerr << "No tested witness for gap " << 2 * (i + __builtin_ctzll(wanted & ~covered)) << '\n';
            return 1;
        }
    }
    std::cout << "Every positive even gap through " << limit << " has a prime pair; "
              << "largest least smaller prime=" << largest_needed << ", first gap=" << first_gap << '\n';
}
