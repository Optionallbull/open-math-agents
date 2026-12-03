// Exact bounded verification of the three A007504 representation conjectures.
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

int main(int argc, char** argv) {
    const int bound = argc > 1 ? std::stoi(argv[1]) : 50000000;
    if (bound < 16867 || bound > 100000000)
        throw std::invalid_argument("bound must be between 16867 and 100000000");

    // A composite's least prime divisor fits in 16 bits under the stated cap.
    std::vector<std::uint16_t> least(bound + 1);
    for (int p = 2; p * p <= bound; ++p)
        if (!least[p])
            for (int n = p * p; n <= bound; n += p)
                if (!least[n]) least[n] = p;
    const auto prime = [&](int n) { return n >= 2 && least[n] == 0; };

    std::vector<int> prefix;
    for (int p = 2, sum = 0; p <= bound; ++p) {
        if (!prime(p)) continue;
        sum += p;
        if (sum > bound) break;
        prefix.push_back(sum);
    }

    // Stewart-Sierpinski criterion. When the distinct primes are processed
    // in increasing order, the next prime is at most 1 + sigma(previous part).
    std::vector<std::uint8_t> practical(bound + 1);
    practical[1] = true;
    for (int n = 2; n <= bound; n += 2) {
        int m = n;
        std::int64_t sigma = 1;
        while (m > 1) {
            const int p = least[m] ? least[m] : m;
            if (p > sigma + 1) break;
            std::int64_t power = 1, geometric_sum = 1;
            do {
                m /= p;
                power *= p;
                geometric_sum += power;
            } while (m % p == 0);
            sigma *= geometric_sum;
        }
        practical[n] = m == 1;
    }

    std::vector<std::uint8_t> two_prefixes(bound + 1);
    for (std::size_t i = 0; i < prefix.size(); ++i) {
        for (std::size_t j = i; j < prefix.size(); ++j) {
            const int total = prefix[i] + prefix[j];
            if (total > bound) break;
            two_prefixes[total] = true;
        }
    }

    int last_three_gap = 0, last_prime_gap = 0, last_practical_gap = 0;
    for (int n = 1; n <= bound; ++n) {
        bool three_ok = false, prime_ok = false, practical_ok = false;
        for (int a : prefix) {
            if (a >= n) break;
            if (2 * a < n) three_ok |= two_prefixes[n - 2 * a];
            prime_ok |= prime(n - a);
            practical_ok |= practical[n - a];
            if (three_ok && prime_ok && practical_ok) break;
        }
        if (!three_ok) last_three_gap = n;
        if (!prime_ok) last_prime_gap = n;
        if (!practical_ok) last_practical_gap = n;
        if ((!three_ok && n >= 5340) || (!prime_ok && n > 16866)
            || (!practical_ok && n > 13392)) {
            std::cout << "Counterexample n=" << n << " three=" << three_ok
                      << " prime=" << prime_ok << " practical=" << practical_ok << '\n';
            return 1;
        }
    }
    std::cout << "Checked inputs 1 through " << bound << " with " << prefix.size()
              << " positive prime-prefix sums.\nLast omissions: " << last_three_gap
              << " (three prefixes), " << last_prime_gap << " (prime), "
              << last_practical_gap << " (practical).\n";
}
