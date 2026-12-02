#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using Int = std::int64_t;

Int inverse(Int value, Int modulus) {
    Int a = value % modulus, b = modulus;
    Int u = 1, v = 0;
    while (b != 0) {
        const Int quotient = a / b;
        const Int remainder = a % b;
        const Int next = u - quotient * v;
        a = b;
        b = remainder;
        u = v;
        v = next;
    }
    return (u % modulus + modulus) % modulus;
}

void square_roots_of_one(int modulus, const std::vector<int>& factor,
                         std::vector<Int>& roots, std::vector<Int>& next) {
    roots.assign(1, 0);
    Int combined = 1;
    while (modulus > 1) {
        const int prime = factor[modulus] == 0 ? modulus : factor[modulus];
        Int power = 1;
        do {
            power *= prime;
            modulus /= prime;
        } while (modulus % prime == 0);

        const std::array<Int, 4> residues{1, power - 1, power / 2 + 1, power / 2 - 1};
        const int count = prime != 2 ? 2 : power == 2 ? 1 : power == 4 ? 2 : 4;
        const Int multiplier = inverse(combined, power);
        next.clear();
        for (const Int root : roots) {
            for (int i = 0; i < count; ++i) {
                const Int delta = (residues[i] - root % power + power) % power;
                next.push_back(root + combined * ((delta * multiplier) % power));
            }
        }
        roots.swap(next);
        combined *= power;
    }
}

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: verify_a234246 LIMIT (49 through 100000000)\n";
        return 2;
    }
    const int limit = std::stoi(argv[1]);
    if (limit < 49 || limit > 100000000) {
        std::cerr << "Limit outside supported range\n";
        return 2;
    }

    std::vector<int> phi(limit + 1), factor(limit + 1);
    std::iota(phi.begin(), phi.end(), 0);
    for (int p = 2; p < limit; ++p) {
        if (phi[p] != p) continue;
        for (int d = p; d < limit; d += p) {
            phi[d] -= phi[d] / p;
            if (factor[d] == 0) factor[d] = p;
        }
    }

    constexpr std::array<int, 9> singletons{4, 5, 8, 9, 12, 13, 24, 33, 49};
    for (int n = 1; n <= 49; ++n) {
        int count = 0;
        for (int d = 1; d < n; ++d) {
            const int square = (n - d) * phi[d] + 1;
            int root = 1;
            while (root * root < square) ++root;
            count += root * root == square;
        }
        const bool singleton = std::binary_search(singletons.begin(), singletons.end(), n);
        if ((count == 1) != singleton || (count == 0) != (6 % n == 0)) {
            std::cerr << "Unexpected count at n=" << n << ": " << count << '\n';
            return 1;
        }
    }

    std::vector<std::uint8_t> hits(limit + 1);
    std::vector<Int> roots, next;
    int remaining = limit - 49;
    int last_d = 0, last_n = 0;
    for (int d = 1; d < limit && remaining != 0; ++d) {
        const Int modulus = phi[d];
        const Int largest_square = (limit - d) * modulus + 1;
        square_roots_of_one(phi[d], factor, roots, next);
        for (Int root : roots) {
            while (root < 2) root += modulus;
            for (; root * root <= largest_square; root += modulus) {
                const Int n = d + (root * root - 1) / modulus;
                if (n <= 49 || hits[n] == 2) continue;
                if (++hits[n] == 2) {
                    --remaining;
                    last_d = d;
                    last_n = static_cast<int>(n);
                }
            }
        }
    }
    if (remaining != 0) {
        for (int n = 50; n <= limit; ++n) {
            if (hits[n] < 2) std::cerr << "n=" << n << " has " << int(hits[n]) << " witnesses\n";
        }
        return 1;
    }
    std::cout << "Verified conjectures 1 and 2 for 1 <= n <= " << limit << '\n'
              << "Last index to reach two witnesses: n=" << last_n << ", d=" << last_d << '\n';
}
