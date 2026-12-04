import argparse
from math import comb

from flint import fmpz_mod_poly_ctx, fmpz_poly


def fibonomial_row(n, fibonacci):
    row = [1]
    for k in range(n):
        coefficient, remainder = divmod(row[-1] * fibonacci[n - k], fibonacci[k + 1])
        assert remainder == 0
        row.append(coefficient)
    return row


def half_degree_polynomial(row):
    x = fmpz_poly([0, 1])
    m = len(row) // 2
    polynomial = fmpz_poly([row[m]])
    lower, upper = fmpz_poly([2]), x
    for coefficient in row[m + 1:]:
        polynomial += coefficient * upper
        lower, upper = upper, x * upper - lower
    return polynomial


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=200)
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("limit must be at least two")

    fibonacci = [0, 1]
    for _ in range(2, args.limit + 1):
        fibonacci.append(fibonacci[-1] + fibonacci[-2])
    field = fmpz_mod_poly_ctx(5)
    for n in range(2, args.limit + 1, 2):
        row = fibonomial_row(n, fibonacci)
        residues = [c % 5 for c in row]
        assert residues == [comb(n, k) * pow(3, k * (n - k), 5) % 5 for k in range(n + 1)]
        assert field(residues).is_irreducible() == (n & (n - 1) == 0)
        half = half_degree_polynomial(row)
        assert int(half(2) * half(-2)) % 5 in (2, 3)
        unit, factors = half.factor()
        if unit != 1 or factors != [(half, 1)]:
            raise SystemExit(f"Unexpected rational factorization at degree {n}")
        if n % 20 == 0:
            print(f"Checked through degree {n}", flush=True)
    print(f"All even degrees through {args.limit} passed")
