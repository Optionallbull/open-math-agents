#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using i64 = int64_t;
using i128 = __int128_t;

int main(int argc, char** argv) {
    const i64 limit = argc == 2 ? std::stoll(argv[1]) : 1000000000;
    if (limit < 30 || limit > 1000000000) return 2;
    std::vector<bool> composite(limit / 2 + 1);
    for (i64 p = 3; p * p <= limit; p += 2) {
        if (composite[p / 2]) continue;
        for (i64 n = p * p; n <= limit; n += 2 * p) composite[n / 2] = true;
    }
    auto is_prime = [&](i64 n) {
        return n == 2 || (3 <= n && n <= limit && n % 2 != 0 && !composite[n / 2]);
    };

    i64 q = 2;
    i64 r = 3;
    i64 triples = 0;
    i64 eligible = 0;
    i64 largest_eligible_q = 0;
    i64 matches = 0;
    for (i64 s = 5; s <= limit; s += 2) {
        if (!is_prime(s)) continue;
        const i64 u = r - q;
        const i64 v = s - q;
        const i64 upper = (2 * v * v + 3 * v) / 3;
        ++triples;
        if (q - 1 <= upper) {
            ++eligible;
            largest_eligible_q = q;
            for (i64 w = 1; 3 * w < u + v; ++w) {
                const i64 a = u + v - 3 * w;
                const i64 c = 2 * w * (u + v) - 2 * u * v;
                const i128 g = i128(w) * u * v;
                auto value = [&](i64 b) { return i128(a) * b * b - i128(c) * b - g; };
                // p = q - (2b - w)/3 must be at least 2.
                i64 lo = q - 1;
                i64 hi = std::min(upper, (3 * (q - 2) + w) / 2);
                if (hi < lo || value(hi) < 0) continue;
                while (lo < hi) {
                    const i64 mid = lo + (hi - lo) / 2;
                    if (value(mid) < 0) lo = mid + 1;
                    else hi = mid;
                }
                const i64 b = lo;
                if (value(b) != 0 || (b + w) % 3 != 0) continue;
                const i64 earlier_base = (b + w) / 3;
                const i64 d = b - q;
                const i64 p = earlier_base - d;
                if (p >= q || !is_prime(p)) continue;
                // Verify the original rational equality by cross multiplication.
                const i128 rhs = i128(earlier_base) *
                    (i128(b + u) * (b + v) + i128(b) * (b + v) + i128(b) * (b + u));
                if (rhs != i128(b) * (b + u) * (b + v)) return 1;
                ++matches;
                std::cout << "d=" << d << " p=" << p << " q=" << q << " r=" << r
                          << " s=" << s << '\n';
            }
        }
        q = r;
        r = s;
    }
    std::cout << "triples=" << triples << " eligible=" << eligible
              << " largest_eligible_q=" << largest_eligible_q << " matches=" << matches << '\n';
}
