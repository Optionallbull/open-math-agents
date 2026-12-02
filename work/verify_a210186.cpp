// Compute the exact least missing divisor of a primorial pair sum.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const unsigned count = argc > 1 ? std::stoul(argv[1]) : 20'000;
    const unsigned cap = argc > 2 ? std::stoul(argv[2]) : 20'000'000;
    if (argc > 3 || count < 1 || count > 50'000 || cap < 2 || cap > 100'000'000)
        throw std::invalid_argument("invalid index count or modulus cap");

    std::vector<bool> composite(cap + 1);
    std::vector<unsigned> primes;
    primes.reserve(count);
    for (unsigned p = 2; p <= cap; ++p) {
        if (composite[p]) continue;
        if (primes.size() < count) primes.push_back(p);
        if (std::uint64_t(p) * p <= cap)
            for (unsigned j = p * p; j <= cap; j += p) composite[j] = true;
    }
    if (primes.size() != count)
        throw std::runtime_error("modulus cap does not contain enough primes");

    // The modulus is a generation number, so one residue array can be reused.
    std::vector<unsigned> seen(cap + 1);
    unsigned next_index = 1, blocks = 0, last = 0;
    for (unsigned m = 2; m <= cap && next_index <= count; ++m) {
        unsigned residue = 1, first_collision = count + 1;
        for (unsigned j = 1; j <= count; ++j) {
            residue = std::uint64_t(residue) * primes[j - 1] % m;
            const unsigned opposite = residue == 0 ? 0 : m - residue;
            if (seen[opposite] == m) {
                first_collision = j;
                break;
            }
            seen[residue] = m;
        }
        if (first_collision <= next_index) continue;

        const unsigned first_checked = std::max(next_index, 2U);
        if (composite[m]) {
            std::cout << "First composite value: a(" << next_index << ")=" << m << '\n';
            return 1;
        }
        if (first_checked < first_collision &&
            m >= std::uint64_t(first_checked) * first_checked) {
            std::cout << "First square-bound failure: a(" << first_checked << ")=" << m << '\n';
            return 1;
        }
        next_index = first_collision;
        last = m;
        ++blocks;
    }
    if (next_index <= count)
        throw std::runtime_error("modulus cap reached before finishing the index range");
    std::cout << "Verified both conjectures for " << count << " sequence indices.\n";
    std::cout << "Distinct least moduli: " << blocks << ".\n";
    std::cout << "a(" << count << ") = " << last << ".\n";
}
