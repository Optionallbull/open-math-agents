// Certify the collision-count interval using a directed-rounding prefix of pi.
#include <algorithm>
#include <cstring>
#include <iostream>
#include <memory>
#include <string_view>

#include <mpfr.h>

int main() {
    constexpr std::size_t last_exponent = 20'000'000;
    constexpr std::size_t window = 12;
    constexpr std::size_t digits = 1 + last_exponent + window;
    constexpr mpfr_prec_t precision = 4 * digits + 64;

    mpfr_t pi_lower, pi_upper;
    mpfr_inits2(precision, pi_lower, pi_upper, static_cast<mpfr_ptr>(nullptr));
    mpfr_const_pi(pi_lower, MPFR_RNDD);
    mpfr_const_pi(pi_upper, MPFR_RNDU);
    mpfr_exp_t lower_exp, upper_exp;
    using MpfrString = std::unique_ptr<char, decltype(&mpfr_free_str)>;
    const MpfrString lower(mpfr_get_str(nullptr, &lower_exp, 10, digits, pi_lower, MPFR_RNDD), mpfr_free_str);
    const MpfrString upper(mpfr_get_str(nullptr, &upper_exp, 10, digits, pi_upper, MPFR_RNDD), mpfr_free_str);
    mpfr_clears(pi_lower, pi_upper, static_cast<mpfr_ptr>(nullptr));

    if (!lower || !upper || lower_exp != 1 || upper_exp != 1
        || std::strcmp(lower.get(), upper.get()) != 0) {
        std::cerr << "Could not certify a common decimal prefix\n";
        return 1;
    }
    const std::string_view prefix(lower.get(), digits);
    if (!prefix.starts_with("314")) {
        std::cerr << "The bound for exponents 0 and 1 could not be certified\n";
        return 1;
    }

    std::size_t run = 0, longest_run = 0, longest_start = 0;
    for (std::size_t position = digits - 1; position > 0; --position) {
        run = prefix[position] == '9' ? run + 1 : 0;
        if (run > longest_run) {
            longest_run = run;
            longest_start = position;
        }
        const std::size_t exponent = position - 1;
        if (2 <= exponent && exponent <= last_exponent
            && run >= std::min(window, exponent - 1)) {
            std::cerr << "Insufficient separation at exponent " << exponent << '\n';
            return 1;
        }
    }

    std::cout << "MPFR " << mpfr_get_version() << '\n'
              << "Certified " << digits - 1 << " decimal places of pi\n"
              << "Longest run of nines: " << longest_run
              << " starting at decimal place " << longest_start << '\n'
              << "Excluded integers for every exponent 0 through " << last_exponent << '\n';
}
