"""Certify the complete multiplicity of values 1 through 95 in OEIS A335898.

The CSV comes from the exact recurrence in oeis-a335898-occurrences.cpp.
The logarithmic envelope is from @gabrielmontufar's Left to Solve note
of 2026-12-03. The base cases and inequalities below use exact rationals.

Write t = log2(n), z = sqrt(t - 5/4), and
U0(t) = C*z - C*C/4, L0(t) = c*z - c*c/4.
The envelope is L0(t)+d <= log2(a(n)) <= U0(t)-d for n >= 1024.

The endpoint checks below establish the envelope for 1024 <= n < 65536.
For the induction, the functions t-U0(t) and t-L0(t) are increasing for
t >= 10, since the derivatives of U0 and L0 are less than one there.
At t >= 16, both arguments t-U0(t) and t-L0(t) are at least 10.
Since C*c = 2, completing the squares gives
L0(t-U0(t)) = L0(t)-1 and U0(t-L0(t)) = U0(t)-1.

For n >= 65536 and x in {n-2, n-1}, let q = floor(x/a(x)).
Using the upper envelope at x and the monotonicity of U0 gives
q >= (n-2)*2^(d-U0(t))-1 >= 2^(t-U0(t)).
For the second inequality, the verified bound
(1-2/65536)*2^d - 1 > 2^-10 >= 2^(U0(t)-t) absorbs rounding.
The lower envelope at x and monotonicity of s-L0(s) give
q <= 2^(t-L0(t)). In particular q >= 1024 and q < n.
Applying the two envelope inequalities inductively at q and adding the
two recurrence summands proves the envelope at n.

To certify that no value <= 95 occurs after N = 2^28, use the upper
envelope at x in {n-2, n-1} for n > N. Then log2(x) >= 27.5 and
U0(27.5)-d < 7.5. Since s-U0(s) is increasing, x/a(x) >= 2^20
and so floor(x/a(x)) >= 2^20. The computed prefix gives a(q) >= 48
on [2^20, N]. Strong induction for q > N extends that lower bound
to the children of every n > N, yielding a(n) >= 96 there.
"""

import csv
import sys
from fractions import Fraction as Q

C = Q(61, 40)
c = Q(80, 61)
d = Q(1, 32)


def ln_bounds(y):
    """Bracket ln(y) for 1 <= y <= 2 via its odd-power series."""
    assert 1 <= y <= 2
    z = (y - 1) / (y + 1)
    partial = 2 * sum(z ** (2 * j + 1) / (2 * j + 1) for j in range(20))
    remainder = 2 * z**41 / (41 * (1 - z**2))
    return partial, partial + remainder


LN2_LOW, LN2_HIGH = ln_bounds(Q(2))


def log2_bounds(n):
    exponent = n.bit_length() - 1
    low, high = ln_bounds(Q(n, 2**exponent))
    return exponent + low / LN2_HIGH, exponent + high / LN2_LOW


def verify(rows):
    assert C >= c > 0 and C * c == 2
    assert C**2 < 4 * (10 - Q(5, 4))
    assert (C + c)**2 < 16 * (10 - Q(5, 4))
    assert C**2 < 4 * (16 - Q(5, 4))
    assert C**2 * (16 - Q(5, 4)) < (6 + C**2 / 4) ** 2
    assert Q(65, 64) ** 32 < 2
    assert (1 - Q(2, 65536)) * Q(65, 64) - 1 > Q(1, 1024)

    base_rows = [r for r in rows.values() if r["base_first"]]
    for row in base_rows:
        value_lo, value_hi = log2_bounds(row["value"])
        start_lo, _ = log2_bounds(row["base_first"])
        _, end_hi = log2_bounds(row["base_last"])
        lower = value_lo + c**2 / 4 - d
        upper = value_hi + C**2 / 4 + d
        assert lower >= 0 and lower**2 >= c**2 * (end_hi - Q(5, 4)), row
        assert upper >= 0 and upper**2 <= C**2 * (start_lo - Q(5, 4)), row

    limit = 2**28
    assert sum(r["count"] for r in rows.values()) == limit
    assert (limit - 1) ** 2 >= 2**55
    assert C**2 * (Q(55, 2) - Q(5, 4)) < (Q(15, 2) + C**2 / 4 + d) ** 2
    assert all(rows[value]["last"] < 2**20 for value in range(1, 48))
    assert all(rows[value]["count"] > 0 for value in range(1, 96))

    print(f"Verified {2 * len(base_rows)} exact logarithmic base inequalities.")
    print("Exact occurrence counts and final indices for 1 through 95:")
    print("value first last count")
    for value in range(1, 96):
        row = rows[value]
        print(value, row["first"], row["last"], row["count"])


if __name__ == "__main__":
    with open(sys.argv[1], encoding="utf-8", newline="") as csv_file:
        values = [{key: int(value) for key, value in row.items()} for row in csv.DictReader(csv_file)]
    verify({row["value"]: row for row in values})
