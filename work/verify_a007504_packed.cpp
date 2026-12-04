// Exact verification by word-parallel translation of the three summand sets.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr Word full = ~Word{0};

class Bits {
    std::vector<Word> words;

public:
    explicit Bits(int limit) : words(limit / 64 + 2) {}

    void set(int n) { words[n / 64] |= Word{1} << (n % 64); }
    void clear(int n) { words[n / 64] &= ~(Word{1} << (n % 64)); }
    bool get(int n) const { return (words[n / 64] >> (n % 64)) & 1; }

    // Bit i gives membership of start+i. A negative index is absent.
    Word slice(int start) const {
        if (start < 0) return start <= -64 ? 0 : words[0] << -start;
        const int word = start / 64;
        const int shift = start % 64;
        return shift == 0 ? words[word]
            : (words[word] >> shift) | (words[word+1] << (64-shift));
    }
};

void practical_products(Bits& practical, const std::vector<int>& primes,
                        int limit, std::size_t start, int value, Word sigma) {
    practical.set(value);
    for (std::size_t i = start; i < primes.size(); ++i) {
        const int p = primes[i];
        if (static_cast<Word>(p) > sigma+1 || p > limit/value) break;
        int next = value;
        Word power = 1, geometric = 1;
        do {
            next *= p;
            power *= p;
            geometric += power;
            practical_products(practical, primes, limit, i+1, next, sigma*geometric);
        } while (next <= limit/p);
    }
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("provide a positive upper bound");
    const int limit = std::stoi(argv[1]);
    if (limit < 16867 || limit > 1'000'000'000) {
        throw std::invalid_argument("bound must be between 16867 and 1000000000");
    }
    Bits prime(limit);
    prime.set(2);
    for (int n = 3; n <= limit; n += 2) prime.set(n);
    for (int p = 3; p*p <= limit; p += 2) {
        if (prime.get(p)) {
            for (int n = p*p; n <= limit; n += 2*p) prime.clear(n);
        }
    }

    // sigma(m)/m <= H_m <= 1+ceil(log2(limit)), by grouping denominators.
    int harmonic_bound = 1;
    for (int n = limit - 1; n > 0; n /= 2) ++harmonic_bound;
    const Word prime_bound = static_cast<Word>(limit) * harmonic_bound;
    std::vector<int> small_primes;
    for (int p = 2; p <= limit && static_cast<Word>(p)*(p-1) <= prime_bound; ++p) {
        if (prime.get(p)) small_primes.push_back(p);
    }
    Bits practical(limit);
    practical_products(practical, small_primes, limit, 0, 1, 1);

    std::vector<int> prefix;
    int sum = 0;
    for (int p = 2; p <= limit; ++p) {
        if (!prime.get(p)) continue;
        if (p > limit - sum) break;
        sum += p;
        prefix.push_back(sum);
    }
    Bits two_prefixes(limit);
    for (std::size_t i = 0; i < prefix.size(); ++i) {
        for (std::size_t j = i; j < prefix.size() && prefix[i]+prefix[j] <= limit; ++j) {
            two_prefixes.set(prefix[i]+prefix[j]);
        }
    }

    std::array<int, 3> last{};
    for (int base = 0; base <= limit; base += 64) {
        Word wanted = full;
        const int final = std::min(base + 63, limit);
        if (final < base + 63) wanted >>= 63-(final-base);
        if (base == 0) wanted &= ~Word{1};
        std::array<Word, 3> covered{};
        for (int a : prefix) {
            if (a >= final) break;
            if ((covered[0] & wanted) != wanted) covered[0] |= two_prefixes.slice(base - 2*a);
            if ((covered[1] & wanted) != wanted) covered[1] |= prime.slice(base - a);
            if ((covered[2] & wanted) != wanted) covered[2] |= practical.slice(base - a);
            if ((covered[0] & covered[1] & covered[2] & wanted) == wanted) break;
        }
        for (std::size_t i = 0; i < covered.size(); ++i) {
            const Word missing = wanted & ~covered[i];
            if (missing) last[i] = base + 63 - __builtin_clzll(missing);
        }
    }
    std::cout << "Checked inputs 1 through " << limit << " with " << prefix.size()
              << " positive prime-prefix sums.\nLast omissions: " << last[0] << ", "
              << last[1] << ", " << last[2] << ".\n";
    return last == std::array<int, 3>{5339, 16866, 13392} ? 0 : 1;
}
