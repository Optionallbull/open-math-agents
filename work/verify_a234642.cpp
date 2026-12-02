// Exact witness search for A234642 through a bound on the odd part.
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U64 = std::uint64_t;

struct SmallWitness {
    unsigned odd_part;
    unsigned odd_witness;
    unsigned twice_witness;
};

static unsigned direct_totient(unsigned x) {
    unsigned result = 0;
    for (unsigned k = 1; k <= x; ++k)
        result += std::gcd(k, x) == 1;
    return result;
}

int main() {
    constexpr unsigned bound = 100'000'000;
    const SmallWitness small[] = {
        {1, 3, 10}, {3, 9, 30}, {5, 25, 50},
        {7, 15, 98}, {9, 21, 90}, {13, 33, 338},
    };
    for (const auto& row : small) {
        if (row.odd_witness % direct_totient(row.odd_witness) != row.odd_part ||
            row.twice_witness % 2 != 0 ||
            row.twice_witness % direct_totient(row.twice_witness) != 2 * row.odd_part)
            throw std::runtime_error("invalid explicit witness");
    }

    std::vector<bool> composite(bound + 1);
    std::vector<unsigned> left_primes;
    for (unsigned p = 2; p < bound; ++p) {
        if (composite[p]) continue;
        if (U64(p) * p <= bound)
            for (unsigned k = p * p; k <= bound; k += p) composite[k] = true;
        if (p >= 5 && p < bound / 2) left_primes.push_back(p);
    }

    unsigned checked = 0;
    for (unsigned sum = 12; sum <= bound; sum += 2) {
        if (sum == 14) continue;  // odd part 13 has an explicit witness above
        bool found = false;
        for (unsigned p : left_primes) {
            const unsigned q = sum - p;
            if (q <= p) break;
            if (composite[q]) continue;
            const U64 x = U64(p) * q;
            const U64 phi = U64(p - 1) * (q - 1);
            if (x % phi != sum - 1 || 2 * x % phi != 2 * (sum - 1))
                throw std::runtime_error("invalid two-prime witness");
            found = true;
            break;
        }
        if (!found) throw std::runtime_error("no restricted Goldbach pair at " + std::to_string(sum));
        ++checked;
    }
    std::cout << "Checked " << checked << " distinct-prime pairs and six explicit cases.\n";
    std::cout << "Every positive odd part through " << bound - 1
              << " has witnesses for itself and twice itself.\n";
}
