import argparse
from concurrent.futures import ProcessPoolExecutor
from math import comb

from flint import fmpz_poly


def reciprocal_coefficients(n):
    return [(comb(n, k) * comb(n + k, k)) ** 2 for k in range(n, -1, -1)]


def check_degree(n):
    reciprocal = fmpz_poly(reciprocal_coefficients(n))
    unit, factors = reciprocal.factor()
    return n, unit == 1 and factors == [(reciprocal, 1)]


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", nargs="?", type=int, default=200)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if not 1 <= args.start <= args.limit or args.jobs < 1:
        parser.error("require 1 <= start <= limit and positive jobs")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for n, irreducible in pool.map(check_degree, range(args.start, args.limit + 1)):
            if not irreducible:
                raise SystemExit(f"Unexpected factorization at degree {n}")
            if n % 10 == 0:
                print(f"Checked through degree {n}", flush=True)
    print(f"Exact factorization confirmed degrees {args.start} through {args.limit}")
