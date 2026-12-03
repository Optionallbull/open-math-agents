// Search Riesel covers of n = p + 2^j with bounded primes and period.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Pair = std::pair<int, int>;

int power_mod(int base, int exponent, int modulus) {
    std::int64_t x = base;
    std::int64_t out = 1;
    for (; exponent > 0; exponent /= 2) {
        if (exponent % 2) out = out * x % modulus;
        x = x * x % modulus;
    }
    return static_cast<int>(out);
}

struct Prime {
    int value;
    int order;
    std::vector<Pair> logs;
    std::vector<int> powers;

    int log(int residue) const {
        const auto it = std::lower_bound(logs.begin(), logs.end(), Pair{residue, 0});
        return it != logs.end() && it->first == residue ? it->second : -1;
    }
};

int main(int argc, char** argv) {
    const int prime_bound = argc > 1 ? std::stoi(argv[1]) : 2000000;
    const int period_bound = argc > 2 ? std::stoi(argv[2]) : 3000;
    if (prime_bound < 3 || period_bound < 1) throw std::invalid_argument("invalid bounds");
    std::vector<int> smallest(prime_bound + 1);
    std::vector<Prime> primes;
    std::vector<std::vector<int>> by_period(period_bound + 1);

    for (int p = 2; p <= prime_bound; ++p) {
        if (smallest[p]) continue;
        smallest[p] = p;
        for (std::int64_t i = std::int64_t(p) * p; i <= prime_bound; i += p)
            if (!smallest[i]) smallest[i] = p;
        if (p == 2) continue;
        int order = p - 1;
        for (int n = p - 1; n > 1;) {
            const int f = smallest[n];
            while (order % f == 0 && power_mod(2, order / f, p) == 1) order /= f;
            do { n /= f; } while (n % f == 0);
        }
        if (order > period_bound) continue;
        Prime prime{p, order, {}, {}};
        for (int j = 0, x = 1; j < order; ++j) {
            prime.logs.emplace_back(x, j);
            prime.powers.push_back(x);
            x = static_cast<int>(2LL * x % p);
        }
        std::sort(prime.logs.begin(), prime.logs.end());
        for (int period = order; period <= period_bound; period += order)
            by_period[period].push_back(static_cast<int>(primes.size()));
        primes.push_back(std::move(prime));
    }

    std::int64_t remaining_periods = 0, exceptional_candidates = 0, checked = 0;
    for (int period = 1; period <= period_bound; ++period) {
        auto& pool = by_period[period];
        int capacity = 0;
        for (int id : pool) capacity += period / primes[id].order;
        if (capacity < period) continue;
        ++remaining_periods;
        std::vector<int> prefix_lcm(pool.size() + 1, 1), suffix_lcm(pool.size() + 1, 1);
        for (std::size_t i = 0; i < pool.size(); ++i)
            prefix_lcm[i + 1] = std::lcm(prefix_lcm[i], primes[pool[i]].order);
        for (std::size_t i = pool.size(); i > 0; --i)
            suffix_lcm[i - 1] = std::lcm(suffix_lcm[i], primes[pool[i - 1]].order);
        if (prefix_lcm.back() < period) continue;  // Smaller period already checked.

        std::vector<int> marks(period, 0);
        int stamp = 0;
        for (std::size_t i = 0; i < pool.size(); ++i) {
            const Prime& p = primes[pool[i]];
            if (std::lcm(prefix_lcm[i], suffix_lcm[i + 1]) % p.order != 0) continue;
            exceptional_candidates += period;

            // Covering the residue r=0 first gives 2^j = 1-p modulo some q.
            ++stamp;
            std::vector<int> candidates;
            for (int id : pool) {
                const Prime& q = primes[id];
                const int residue = (1 - p.value % q.value + q.value) % q.value;
                const int j0 = q.log(residue);
                if (j0 < 0) continue;
                for (int j = j0; j < period; j += q.order) {
                    if (marks[j] == stamp) continue;
                    marks[j] = stamp;
                    candidates.push_back(j);
                }
            }
            std::vector<Pair> classes;
            std::vector<bool> covered(period);
            std::vector<int> residues(pool.size());
            for (int j : candidates) {
                ++checked;
                for (std::size_t k = 0; k < pool.size(); ++k) {
                    const Prime& q = primes[pool[k]];
                    residues[k] = (std::int64_t(p.value) + q.powers[j % q.order]) % q.value;
                }
                bool first_classes_covered = true;
                for (int r = 1; r < std::min(period, 12); ++r) {
                    bool hit = false;
                    for (std::size_t k = 0; k < pool.size() && !hit; ++k) {
                        const Prime& q = primes[pool[k]];
                        hit = residues[k] == q.powers[r % q.order];
                    }
                    if (!hit) {
                        first_classes_covered = false;
                        break;
                    }
                }
                if (!first_classes_covered) continue;
                classes.clear();
                int active_capacity = 0;
                for (std::size_t k = 0; k < pool.size(); ++k) {
                    const Prime& q = primes[pool[k]];
                    const int r = q.log(residues[k]);
                    if (r < 0) continue;
                    active_capacity += period / q.order;
                    classes.emplace_back(r, q.order);
                }
                if (active_capacity < period) continue;
                std::fill(covered.begin(), covered.end(), false);
                for (const auto& [r, order] : classes)
                    for (int k = r; k < period; k += order) covered[k] = true;
                if (std::all_of(covered.begin(), covered.end(), [](bool x) { return x; })) {
                    std::cout << "Cover found: period=" << period << " p=" << p.value
                              << " j=" << j << '\n';
                    for (int id : pool) {
                        const Prime& q = primes[id];
                        const int r = q.log((std::int64_t(p.value) + q.powers[j % q.order]) % q.value);
                        if (r >= 0) std::cout << q.value << ": " << r << " mod " << q.order << '\n';
                    }
                    return 1;
                }
            }
        }
    }
    std::cout << "No cover with primes <= " << prime_bound << " and period <= " << period_bound
              << "; " << remaining_periods << " periods pass density, " << exceptional_candidates
              << " pairs pass the order test, " << checked << " pass the residue-0 test.\n";
}
