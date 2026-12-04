#include <array>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

#include <gmpxx.h>

// A cube equal to base^5 + Delta must remain a cube modulo each modulus.
template <unsigned Mod, int Delta, bool PrimeBases>
bool possible(unsigned long base) {
    static const auto allowed = [] {
        std::array<bool, Mod> cubes{}, fifths{};
        for (unsigned i = PrimeBases ? 1 : 0; i < Mod; ++i) {
            cubes[i * i * i % Mod] = true;
        }
        for (std::uint64_t i = PrimeBases ? 1 : 0; i < Mod; ++i) {
            fifths[i] = cubes[(i * i * i * i * i + (Mod + Delta)) % Mod];
        }
        return fifths;
    }();
    return allowed[base % Mod];
}

template <int Delta, bool PrimeBases>
bool search(const mpz_class& lower, const mpz_class& upper,
            unsigned long first, unsigned long last) {
    const unsigned long step = PrimeBases ? 18 : 2;
    const unsigned long period = step * 7 * 13 * 19 * 37 * 43;
    std::vector<unsigned long> residues;
    // A nonzero cube modulo nine is 1 or -1. For units, fifth^5 + Delta
    // can take one of those values only if fifth is -1 for +2 or 1 for -2.
    const unsigned long initial = PrimeBases && Delta == 2 ? 17 : 1;
    for (unsigned long residue = initial; residue < period; residue += step) {
        if (possible<7, Delta, PrimeBases>(residue)
            && possible<13, Delta, PrimeBases>(residue)
            && possible<19, Delta, PrimeBases>(residue)
            && possible<37, Delta, PrimeBases>(residue)
            && possible<43, Delta, PrimeBases>(residue)) {
            residues.push_back(residue);
        }
    }

    mpz_class fifth, cube, root;
    std::uint64_t exact_tests = 0;
    for (auto block = first - first % period; block <= last; block += period) {
        for (const auto residue : residues) {
            const auto base = block + residue;
            if (base < first || base > last
                || !possible<67, Delta, PrimeBases>(base)
                || !possible<73, Delta, PrimeBases>(base)
                || !possible<79, Delta, PrimeBases>(base)
                || !possible<97, Delta, PrimeBases>(base)
                || !possible<103, Delta, PrimeBases>(base)
                || !possible<109, Delta, PrimeBases>(base)
                || !possible<127, Delta, PrimeBases>(base)) {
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

int main(int argc, char** argv) {
    const bool extension = argc == 2 && std::string_view(argv[1]) == "--extend";
    if (argc != 1 && !extension) {
        std::cerr << "Usage: verify-a113609-mixed [--extend]\n";
        return 2;
    }
    mpz_class lower, upper, fifth_limit, root;
    mpz_ui_pow_ui(lower.get_mpz_t(), 10, extension ? 56 : 45);
    mpz_ui_pow_ui(upper.get_mpz_t(), 10, extension ? 61 : 56);
    mpz_root(root.get_mpz_t(), lower.get_mpz_t(), 5);
    const auto first = root.get_ui() + 1;
    fifth_limit = upper + 2;
    mpz_root(root.get_mpz_t(), fifth_limit.get_mpz_t(), 5);
    const auto last = root.get_ui();

    std::cout << "Fifth-power base range: " << first << " through " << last << '\n';
    const bool clear = extension
        ? search<2, true>(lower, upper, first, last) && search<-2, true>(lower, upper, first, last)
        : search<2, false>(lower, upper, first, last) && search<-2, false>(lower, upper, first, last);
    if (!clear) {
        return 1;
    }
    std::cout << "Cube and fifth-power neighbors found: 0\n";
}
