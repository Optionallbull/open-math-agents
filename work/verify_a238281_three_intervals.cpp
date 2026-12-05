// Exact search for equal prime counts in three adjacent intervals.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using U64 = std::uint64_t;

std::vector<unsigned> small_primes(unsigned limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<unsigned> primes;
    for (unsigned candidate = 2; candidate <= limit; ++candidate) {
        if (composite[candidate]) continue;
        primes.push_back(candidate);
        if (candidate > limit / candidate) continue;
        for (unsigned multiple = candidate * candidate; multiple <= limit; multiple += candidate) {
            composite[multiple] = true;
        }
    }
    return primes;
}

class PrimeCounts {
public:
    PrimeCounts(U64 limit, const std::vector<unsigned>& primes)
        : composite_((limit + 127) / 128), prefix_(composite_.size()) {
        constexpr U64 segment_words = 1 << 14;
        #pragma omp parallel for schedule(dynamic)
        for (U64 start = 0; start < composite_.size(); start += segment_words) {
            const U64 end = std::min<U64>(start + segment_words, composite_.size());
            const U64 first_odd = 128 * start + 1;
            const U64 last_odd = 128 * end - 1;
            for (U64 prime : primes) {
                if (prime == 2) continue;
                if (prime * prime > last_odd) break;
                U64 first_multiple = std::max(prime * prime, ((first_odd + prime - 1) / prime) * prime);
                if ((first_multiple & 1) == 0) first_multiple += prime;
                for (U64 index = first_multiple / 2; index < end * 64; index += prime) {
                    composite_[index / 64] |= U64{1} << (index % 64);
                }
            }
        }
        composite_[0] |= 1; // The odd number 1 is not prime.
        std::uint32_t count = 1; // The prime 2 is outside the odd bitset.
        for (U64 word = 0; word < composite_.size(); ++word) {
            prefix_[word] = count;
            count += std::popcount(~composite_[word]);
        }
    }

    unsigned operator()(U64 x) const {
        if (x < 2) return 0;
        const U64 index = (x - 1) / 2;
        const U64 word = index / 64;
        const U64 mask = UINT64_MAX >> (63 - index % 64);
        return prefix_[word] + std::popcount(~composite_[word] & mask);
    }

private:
    std::vector<U64> composite_;
    std::vector<std::uint32_t> prefix_;
};

struct Witness {
    unsigned k = 0;
    unsigned count = 0;
};

int main() {
    constexpr unsigned first_n = 40'001;
    constexpr unsigned last_n = 120'000;
    constexpr U64 limit = 40'000'000'000;
    constexpr unsigned small_limit = 2'000'000;
    static_assert(U64{small_limit} * small_limit >= limit + 127);
    const std::vector<unsigned> primes = small_primes(small_limit);
    if (primes.size() < last_n) return 1;

    const PrimeCounts pi(limit, primes);
    std::cerr << "Sieved through " << limit << ", pi(limit) = " << pi(limit) << '\n';
    std::vector<Witness> witnesses(last_n + 1);
    #pragma omp parallel for schedule(dynamic, 32)
    for (unsigned n = first_n; n <= last_n; ++n) {
        const U64 p_n = primes[n - 1];
        const U64 max_k = std::min(p_n - 1, limit / n - 3);
        const unsigned first = pi(n);
        const unsigned second = pi(U64{2} * n);
        unsigned previous = second - first;
        unsigned cumulative = pi(U64{3} * n);
        unsigned current = cumulative - second;
        for (unsigned k = 1; k <= max_k; ++k) {
            const unsigned next_cumulative = pi((U64{k} + 3) * n);
            const unsigned next = next_cumulative - cumulative;
            if (previous == current && current == next) {
                witnesses[n] = {k, next};
                break;
            }
            previous = current;
            current = next;
            cumulative = next_cumulative;
        }
    }

    unsigned failures = 0, witnesses_at_least_n = 0;
    unsigned largest_k_n = first_n, largest_ratio_n = first_n, largest_endpoint_n = first_n;
    auto endpoint = [&witnesses](unsigned n) { return (U64{witnesses[n].k} + 3) * n; };
    for (unsigned n = first_n; n <= last_n; ++n) {
        const unsigned k = witnesses[n].k;
        if (k == 0) {
            ++failures;
            std::cerr << "No witness within searched window at n = " << n << '\n';
            continue;
        }
        if (k >= n) ++witnesses_at_least_n;
        if (k > witnesses[largest_k_n].k) largest_k_n = n;
        if (U64{k} * primes[largest_ratio_n - 1] > U64{witnesses[largest_ratio_n].k} * primes[n - 1]) {
            largest_ratio_n = n;
        }
        if (endpoint(n) > endpoint(largest_endpoint_n)) largest_endpoint_n = n;
    }
    if (failures != 0) return 1;
    std::cout << "Verified all " << last_n - first_n + 1 << " widths from "
              << first_n << " through " << last_n << '\n'
              << "Least witness is at least n in " << witnesses_at_least_n << " cases\n";
    auto print_record = [&witnesses, &primes, &endpoint](const char* label, unsigned n) {
        std::cout << label << " n=" << n << " k=" << witnesses[n].k
                  << " p_n=" << primes[n - 1] << " count=" << witnesses[n].count
                  << " endpoint=" << endpoint(n) << '\n';
    };
    print_record("Largest least k", largest_k_n);
    print_record("Largest least k/p_n", largest_ratio_n);
    print_record("Largest endpoint", largest_endpoint_n);
}
