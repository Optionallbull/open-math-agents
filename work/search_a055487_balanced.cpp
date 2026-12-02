#include <gmpxx.h>

#include <iostream>
#include <random>
#include <vector>

int main() {
    constexpr int first = 301;
    constexpr int last = 400;
    std::vector<int> primes;
    for (int k = 2; k <= last; ++k) {
        bool prime = true;
        for (int p : primes) {
            if (p * p > k) break;
            if (k % p == 0) {
                prime = false;
                break;
            }
        }
        if (prime) primes.push_back(k);
    }

    std::mt19937_64 random(55487301);
    for (int n = first; n <= last; ++n) {
        mpz_class factorial, root;
        mpz_fac_ui(factorial.get_mpz_t(), n);
        mpz_sqrt(root.get_mpz_t(), factorial.get_mpz_t());
        std::vector<std::vector<mpz_class>> powers;
        for (int p : primes) {
            if (p > n) break;
            int exponent = 0;
            for (int remaining = n / p; remaining; remaining /= p)
                exponent += remaining;
            powers.emplace_back(1, 1);
            while (exponent-- > 0) powers.back().push_back(powers.back().back() * p);
        }

        std::vector<unsigned> exponents(powers.size());
        for (int trial = 1; trial <= 2'000'000; ++trial) {
            mpz_class x = 1;
            for (unsigned i = 1; i < powers.size(); ++i) {
                const unsigned total = powers[i].size() - 1;
                const unsigned minimum = total > 1 ? 1 : 0;
                std::uniform_int_distribution<unsigned> choose(minimum, total - minimum);
                exponents[i] = choose(random);
                x *= powers[i][exponents[i]];
            }
            if (x > root) continue;
            mpz_class quotient = root / x;
            unsigned twos = mpz_sizeinbase(quotient.get_mpz_t(), 2) - 1;
            x <<= twos;
            if (2 * x * x < factorial) {
                x <<= 1;
                ++twos;
            }
            if (twos == 0 || twos >= powers[0].size() - 1) continue;
            exponents[0] = twos;
            mpz_class y = factorial / x;
            if (x == y || x * x > 2 * factorial || y * y > 2 * factorial) continue;
            mpz_class p = x + 1;
            mpz_class q = y + 1;
            if (mpz_probab_prime_p(p.get_mpz_t(), 12) == 0 ||
                mpz_probab_prime_p(q.get_mpz_t(), 12) == 0) continue;
            std::cout << n;
            for (unsigned e : exponents) std::cout << ' ' << e;
            std::cout << std::endl;
            std::cerr << n << ' ' << trial << std::endl;
            break;
        }
    }
}
