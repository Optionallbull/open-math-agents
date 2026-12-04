#!/usr/bin/env python3
"""Check bounded-degree cases of Sun's polynomial irreducibility conjecture."""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from math import comb

from sympy import Poly, ZZ, symbols


def check_degree(n):
    x = symbols("x")
    # These coefficients are in descending degree for x^n g_n(1/x).
    coefficients = [comb(n, k)**2 * comb(2*k, k) for k in range(n + 1)]
    reciprocal = Poly.from_list(coefficients, gens=x, domain=ZZ)
    return n, reciprocal.is_irreducible


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if args.bound < 1 or args.jobs < 1:
        parser.error("bound and jobs must be positive")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        for n, irreducible in pool.map(check_degree, range(1, args.bound + 1)):
            if not irreducible:
                raise SystemExit(f"reducible polynomial at n={n}")
            if n % 10 == 0:
                print(f"checked through n={n}", flush=True)
    print(f"exact factorization confirmed every n from 1 through {args.bound}")


if __name__ == "__main__":
    main()
