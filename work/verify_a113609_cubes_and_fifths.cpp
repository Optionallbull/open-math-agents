#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

#include <gmpxx.h>

// A cube equal to base^5 + Delta must remain a cube modulo each modulus.
template <unsigned Mod, int Delta>
bool possible(unsigned long base) {
    static const auto allowed = [] {
        std::array<bool, Mod> cubes{}, fifths{};
        for (unsigned i = 0; i < Mod; ++i) {
            cubes[i * i * i % Mod] = true;
        }
        for (std::uint64_t i = 0; i < Mod; ++i) {
            fifths[i] = cubes[(i * i * i * i * i + (Mod + Delta)) % Mod];
        }
        return fifths;
    }();
    return allowed[base % Mod];
}

template <int Delta>
bool search(const mpz_class& lower, const mpz_class& upper,
            unsigned long first, unsigned long last) {
    const unsigned long period = 2UL * 7 * 13 * 19 * 37 * 43;
    std::vector<unsigned long> residues;
    for (unsigned long residue = 1; residue < period; residue += 2) {
        if (possible<7, Delta>(residue) && possible<13, Delta>(residue)
            && possible<19, Delta>(residue) && possible<37, Delta>(residue)
            && possible<43, Delta>(residue)) {
            residues.push_back(residue);
        }
    }

    mpz_class fifth, cube, root;
    std::uint64_t exact_tests = 0;
    for (auto block = first - first % period; block <= last; block += period) {
        for (const auto residue : residues) {
            const auto base = block + residue;
            if (base < first || base > last
                || !possible<67, Delta>(base) || !possible<73, Delta>(base)
                || !possible<79, Delta>(base) || !possible<97, Delta>(base)
                || !possible<103, Delta>(base) || !possible<109, Delta>(base)
                || !possible<127, Delta>(base)) {
                continue;
            }
            mpz_ui_pow_ui(fifth.get_mpz_t(), base, 5);
            cube = fifth + Delta;
            const mpz_class& smaller = Delta == 2 ? fifth : cube;
            if (smaller <= lower || smaller > upper) {
                continue;
            }
            ++exact_tests;
            if (mpz_root(root.get_mpz_t(), cube.get_mpz_t(), 3)) {
                std::cerr << "Found fifth power " << fifth << " and cube " << cube << '\n';
                return false;
            }
        }
    }
    std::cout << "Cube minus fifth power: " << Delta
              << ", wheel residues: " << residues.size()
              << ", exact cube-root tests: " << exact_tests << '\n';
    return true;
}

int main() {
    mpz_class lower, upper, fifth_limit, root;
    mpz_ui_pow_ui(lower.get_mpz_t(), 10, 45);
    mpz_ui_pow_ui(upper.get_mpz_t(), 10, 56);
    mpz_root(root.get_mpz_t(), lower.get_mpz_t(), 5);
    const auto first = root.get_ui() + 1;
    fifth_limit = upper + 2;
    mpz_root(root.get_mpz_t(), fifth_limit.get_mpz_t(), 5);
    const auto last = root.get_ui();

    std::cout << "Fifth-power base range: " << first << " through " << last << '\n';
    if (!search<2>(lower, upper, first, last) || !search<-2>(lower, upper, first, last)) {
        return 1;
    }
    std::cout << "Cube and fifth-power neighbors found: 0\n";
}
