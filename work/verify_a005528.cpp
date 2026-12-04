#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using u64 = std::uint64_t;

u64 power_mod(u64 base, u64 exponent, u64 modulus) {
    u64 value = 1;
    while (exponent != 0) {
        if (exponent % 2 != 0) value = value * base % modulus;
        base = base * base % modulus;
        exponent /= 2;
    }
    return value;
}

int main(int argc, char** argv) {
    const u64 bound = argc == 2 ? std::stoull(argv[1]) : 100000000;
    if (bound < 2 || bound > 100000000) return 2;
    std::vector<bool> composite(bound / 2 + 1);
    for (u64 p = 3; p * p < bound; p += 2) {
        if (composite[p / 2]) continue;
        for (u64 k = p * p; k < bound; k += 2 * p) composite[k / 2] = true;
    }

    std::vector<u64> residual(bound);
    for (u64 k = 2; k < bound; ++k) {
        // For odd k, k^2+1 has exactly one factor of 2.
        residual[k] = (k * k + 1) / (k % 2 == 0 ? 1 : 2);
    }

    for (u64 p = 5; p < bound; p += 4) {
        if (composite[p / 2]) continue;
        u64 nonresidue = 2;
        while (power_mod(nonresidue, (p - 1) / 2, p) != p - 1) ++nonresidue;
        const u64 r = power_mod(nonresidue, (p - 1) / 4, p);
        // The two roots of -1 are r and p-r. Remove p only when p <= k.
        for (u64 root : {r, p - r}) {
            for (u64 k = p + root; k < bound; k += p) {
                do { residual[k] /= p; } while (residual[k] % p == 0);
            }
        }
    }

    u64 count = 1; // k=1 has largest prime factor 2.
    u64 checkpoint = 10;
    for (u64 k = 2; k < bound; ++k) {
        if (k == checkpoint) {
            std::cout << "C(" << k << ")=" << count << '\n';
            checkpoint *= 10;
        }
        if (residual[k] >= 2 * k) ++count;
    }
    std::cout << "C(" << bound << ")=" << count << '\n';
}
