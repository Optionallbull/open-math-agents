// OEIS A352189, registered hypothesis oeis-a352189.R1.H2.
// https://lefttosolve.com/p/oeis-a352189.R1.H2
//
// Reproduce with:
//   g++ -O3 -std=c++17 work/oeis-a352189-search.cpp -o /tmp/a352189
//   /tmp/a352189 2000000 12000000
//
// Local result: all 1,921,910 composites in the first 2,000,000 terms
// exceeded the smallest prime absent at their index. There were 78,089
// prime terms. The last value was 1,988,710 and the maximum was 7,274,777.
// All first 20,000 terms matched https://oeis.org/A352187/b352187.txt.
//
// A coprime candidate exists exactly when some prime divisor p of the
// last term does not divide the previous term. In that case infinitely
// many powers of p are eligible except for the finitely many seen terms.
// For each eligible p the loop searches its unused multiples in order.
// When p is coprime to the previous term, gcd(p * k, prior) = 1 is
// equivalent to gcd(k, prior) = 1. The least candidate over the factors
// is thus the greedy choice. Increasing the sieve bound cannot change a
// successful prefix because every larger candidate loses to the minimum.
//
// The limit is for this finite search. The unbounded H2 remains open.

#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>

int main(int argc, char** argv) {
    int steps = argc > 1 ? std::atoi(argv[1]) : 1000000;
    int limit = argc > 2 ? std::atoi(argv[2]) : 6000000;
    if (steps < 2 || limit < 3) return 2;
    std::vector<int> smallest_factor(limit + 1);
    std::vector<int> primes;
    for (int n = 2; n <= limit; ++n) {
        if (smallest_factor[n] == 0) {
            smallest_factor[n] = n;
            primes.push_back(n);
        }
        for (int p : primes) {
            if (p > smallest_factor[n] || std::int64_t(p) * n > limit) break;
            smallest_factor[p * n] = p;
        }
    }

    std::vector<bool> used(limit + 1);
    std::vector<int> first_unused_multiplier(limit + 1, 1);
    used[1] = used[2] = true;
    std::size_t next_prime = 1;
    int prior = 1, last = 2, maximum = 2;
    int first_late_composite = 0, late_index = 0;
    int first_missing_at_prime = 0, offending_prime = 0;
    int lowest_unused = 3;
    int checked_composites = 0, prime_terms = 1;
    for (int index = 3; index <= steps; ++index) {
        std::vector<int> factors;
        bool require_coprime = false;
        for (int n = last; n > 1;) {
            int p = smallest_factor[n];
            factors.push_back(p);
            if (prior % p != 0) require_coprime = true;
            do { n /= p; } while (n % p == 0);
        }

        int candidate = limit + 1;
        for (int p : factors) {
            if (require_coprime && prior % p == 0) continue;
            int& first = first_unused_multiplier[p];
            while (first <= limit / p && used[p * first]) ++first;
            for (int k = first; k <= (candidate - 1) / p; ++k) {
                int multiple = p * k;
                if (!used[multiple] && (!require_coprime || std::gcd(k, prior) == 1)) {
                    candidate = multiple;
                    break;
                }
            }
        }

        if (candidate > limit || next_prime == primes.size()) {
            std::cerr << "Sieve bound exhausted at index " << index << '\n';
            return 1;
        }
        const bool prime = smallest_factor[candidate] == candidate;
        if (prime) {
            if (candidate != primes[next_prime]) {
                std::cerr << "Primes out of order at index " << index << '\n';
                return 1;
            }
            ++prime_terms;
            ++next_prime;
            if (first_missing_at_prime == 0 && lowest_unused != candidate) {
                offending_prime = candidate;
                first_missing_at_prime = lowest_unused;
            }
        } else {
            ++checked_composites;
            if (first_late_composite == 0 && candidate < primes[next_prime]) {
                first_late_composite = candidate;
                late_index = index;
            }
        }
        used[candidate] = true;
        while (lowest_unused <= limit && used[lowest_unused]) ++lowest_unused;
        prior = last;
        last = candidate;
        maximum = std::max(maximum, candidate);
    }
    std::cout << "terms " << steps << ", last value " << last << ", maximum " << maximum
        << ", prime terms " << prime_terms << ", composites " << checked_composites << '\n';
    if (next_prime < primes.size()) std::cout << "next missing prime " << primes[next_prime] << '\n';
    std::cout << "first composite below the next missing prime " << first_late_composite
        << ", index " << late_index << '\n'
        << "first prime with a smaller missing value " << offending_prime
        << ", missing value " << first_missing_at_prime << '\n';
}
