#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr Word full = ~Word{0};

Word slice(const std::vector<Word>& bits, int start) {
    if (start < 0) return start <= -64 ? 0 : bits[0] << -start;
    const int word = start / 64;
    const int shift = start % 64;
    return shift == 0 ? bits[word] : (bits[word] >> shift) | (bits[word + 1] << (64 - shift));
}

int main(int argc, char** argv) {
    const int limit = argc == 2 ? std::stoi(argv[1]) : 1000000000;
    if (limit < 3070 || limit > 1000000000) return 2;
    std::vector<int> primes;
    std::vector<int> weights;
    for (int p = 2; ; ++p) {
        bool prime = true;
        for (int q : primes) {
            if (q * q > p) break;
            if (p % q == 0) {
                prime = false;
                break;
            }
        }
        if (!prime) continue;
        if (p > limit / static_cast<int>(primes.size() + 1)) break;
        primes.push_back(p);
        weights.push_back(static_cast<int>(primes.size()) * p);
    }

    std::vector<Word> pairs(limit / 64 + 2);
    for (std::size_t i = 0; i < weights.size(); ++i) {
        for (std::size_t j = i; j < weights.size() && weights[i] + weights[j] <= limit; ++j) {
            const int sum = weights[i] + weights[j];
            pairs[sum / 64] |= Word{1} << (sum % 64);
        }
    }
    std::vector<int> small_pairs;
    for (int n = 0; n <= std::min(limit, 1000000); ++n) {
        if ((pairs[n / 64] >> (n % 64)) & 1) small_pairs.push_back(n);
    }

    int worst_offset = 0;
    int first_worst = 0;
    for (int start = 3070; start <= limit; start += 64) {
        const int count = std::min(64, limit - start + 1);
        const Word wanted = count == 64 ? full : (Word{1} << count) - 1;
        Word covered = 0;
        for (int offset : small_pairs) {
            if (offset >= start + count) break;
            const Word missing = wanted & ~covered;
            covered |= slice(pairs, start - offset);
            if ((covered & wanted) != wanted) continue;
            if (offset > worst_offset) {
                worst_offset = offset;
                first_worst = start + __builtin_ctzll(missing);
            }
            break;
        }
        if ((covered & wanted) != wanted) {
            std::cerr << "No representation with a small pair for n="
                      << start + __builtin_ctzll(wanted & ~covered) << '\n';
            return 1;
        }
    }
    std::cout << "Covered 3070 through " << limit << " using " << weights.size()
              << " weighted primes. Largest least pair sum=" << worst_offset
              << ", first at n=" << first_worst << '\n';
}
