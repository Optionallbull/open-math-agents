#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using Integer = std::uint64_t;

static Integer modular_power(Integer base, Integer exponent, Integer modulus) {
    Integer result = 1;
    for (; exponent != 0; exponent >>= 1) {
        if (exponent & 1) {
            result = result * base % modulus;
        }
        base = base * base % modulus;
    }
    return result;
}

// Tonelli-Shanks for the known quadratic residue 5 at a split prime.
static Integer square_root_of_five(Integer prime) {
    if (prime % 4 == 3) {
        return modular_power(5, (prime + 1) / 4, prime);
    }
    Integer odd_part = prime - 1;
    unsigned height = 0;
    while (odd_part % 2 == 0) {
        odd_part /= 2;
        ++height;
    }
    Integer nonresidue = 2;
    while (modular_power(nonresidue, (prime - 1) / 2, prime) != prime - 1) {
        ++nonresidue;
    }
    Integer step = modular_power(nonresidue, odd_part, prime);
    Integer power = modular_power(5, odd_part, prime);
    Integer root = modular_power(5, (odd_part + 1) / 2, prime);
    while (power != 1) {
        unsigned index = 1;
        Integer square = power * power % prime;
        while (square != 1) {
            square = square * square % prime;
            ++index;
        }
        Integer adjustment = step;
        for (unsigned j = 0; j < height - index - 1; ++j) {
            adjustment = adjustment * adjustment % prime;
        }
        step = adjustment * adjustment % prime;
        power = power * step % prime;
        root = root * adjustment % prime;
        height = index;
    }
    return root;
}

static Integer polynomial(Integer k) {
    return k * k + 3 * k + 1;
}

static bool admissible_residue(Integer residue) {
    const Integer value = polynomial(residue);
    return value % 5 != 0 && value % 11 != 0 && value % 19 != 0;
}

int main() {
    constexpr Integer limit = 1'000'000'000;
    constexpr Integer modulus = 5 * 11 * 19;
    const Integer factor_limit = limit + 1;
    std::vector<bool> composite_odd(factor_limit / 2 + 1);
    for (Integer p = 3; p <= factor_limit / p; p += 2) {
        if (composite_odd[p / 2]) {
            continue;
        }
        for (Integer multiple = p * p; multiple <= factor_limit; multiple += 2 * p) {
            composite_odd[multiple / 2] = true;
        }
    }

    std::vector<bool> composite_value(limit + 1);
    const auto mark = [&](Integer prime, Integer first) {
        if (first == 0) {
            first += prime;
        }
        if (polynomial(first) == prime) {
            first += prime;
        }
        for (Integer k = first; k <= limit; k += prime) {
            composite_value[k] = true;
        }
    };
    Integer checked_roots = 0;
    for (Integer p = 3; p <= factor_limit; p += 2) {
        if (composite_odd[p / 2]) {
            continue;
        }
        if (p == 5) {
            mark(5, 1);
            continue;
        }
        if (p % 5 != 1 && p % 5 != 4) {
            continue;
        }
        const Integer root = square_root_of_five(p);
        if (root == 0 || root * root % p != 5) {
            std::cerr << "Invalid square root at " << p << '\n';
            return 1;
        }
        ++checked_roots;
        const Integer inverse_two = (p + 1) / 2;
        mark(p, ((root + p - 3) * inverse_two) % p);
        mark(p, ((2 * p - root - 3) * inverse_two) % p);
    }

    std::array<Integer, modulus> count_by_residue{};
    Integer total = 0;
    for (Integer k = 1, residue = 1; k <= limit; ++k) {
        if (!composite_value[k]) {
            ++total;
            ++count_by_residue[residue];
        }
        if (++residue == modulus) {
            residue = 0;
        }
    }
    Integer low = limit, high = 0, low_residue = 0, high_residue = 0;
    Integer allowed = 0, exceptional_count = 0;
    std::cout << "residue,count\n";
    for (Integer residue = 0; residue < modulus; ++residue) {
        const Integer count = count_by_residue[residue];
        std::cout << residue << ',' << count << '\n';
        if (!admissible_residue(residue)) {
            exceptional_count += count;
            if (count != (1 <= residue && residue <= 3 ? 1 : 0)) {
                std::cerr << "Unexpected count in excluded residue " << residue << '\n';
                return 1;
            }
            continue;
        }
        ++allowed;
        if (count < low) {
            low = count;
            low_residue = residue;
        }
        if (count > high) {
            high = count;
            high_residue = residue;
        }
    }
    std::cout << "total " << total << ", root checks " << checked_roots
              << ", admissible classes " << allowed << ", exceptions " << exceptional_count
              << ", min " << low << " at " << low_residue
              << ", max " << high << " at " << high_residue << '\n';
}
