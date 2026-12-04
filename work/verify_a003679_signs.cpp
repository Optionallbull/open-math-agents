#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

bool check_sign_class(int limit, int sign) {
    std::vector<int> values;
    for (std::int64_t k = sign == -1 ? 1 : 0; ; ++k) {
        const std::int64_t value = k * (3 * k + sign) / 2;
        if (value > limit) break;
        values.push_back(value);
    }

    std::vector<std::uint8_t> pairs(limit + 1);
    for (std::size_t i = 0; i < values.size(); ++i) {
        for (std::size_t j = i; j < values.size() && values[i] + values[j] <= limit; ++j) {
            pairs[values[i] + values[j]] = 1;
        }
    }

    int omitted = 0;
    int last_omitted = -1;
    for (int n = 0; n <= limit; ++n) {
        bool covered = false;
        for (int a : values) {
            if (3 * a > n) break;
            if (pairs[n - a]) {
                covered = true;
                break;
            }
        }
        if (!covered) {
            ++omitted;
            last_omitted = n;
        }
    }
    std::cout << "positive roots congruent to " << (sign == -1 ? 5 : 1)
              << " mod 6: " << omitted << " omissions, last " << last_omitted
              << ", tested through " << limit << '\n';
    return last_omitted <= 33066;
}

int main(int argc, char** argv) {
    const int limit = argc == 2 ? std::stoi(argv[1]) : 100000000;
    if (limit < 33067 || limit > 100000000) return 2;
    const bool residue_one_covered = check_sign_class(limit, 1);
    const bool residue_five_covered = check_sign_class(limit, -1);
    return residue_one_covered && residue_five_covered ? 0 : 1;
}
