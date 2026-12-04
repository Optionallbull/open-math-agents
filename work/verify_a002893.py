#!/usr/bin/env python3
"""Check bounded-degree cases of Sun's polynomial irreducibility conjecture."""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from math import comb

def check_degree(n, backend="sympy"):
    # These coefficients are in descending degree for x^n g_n(1/x).
    coefficients = [comb(n, k)**2 * comb(2*k, k) for k in range(n + 1)]
    if backend == "flint":
        from flint import fmpz_poly

        reciprocal = fmpz_poly(coefficients[::-1])
        unit, factors = reciprocal.factor()
        return n, unit == 1 and factors == [(reciprocal, 1)]

    from sympy import Poly, ZZ, symbols

    x = symbols("x")
    reciprocal = Poly.from_list(coefficients, gens=x, domain=ZZ)
    return n, reciprocal.is_irreducible


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--start", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--backend", choices=("sympy", "flint"), default="sympy")
    args = parser.parse_args()
    if not 1 <= args.start <= args.bound or args.jobs < 1:
        parser.error("require 1 <= start <= bound and positive jobs")
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        jobs = pool.map(partial(check_degree, backend=args.backend),
                        range(args.start, args.bound + 1))
        for n, irreducible in jobs:
            if not irreducible:
                raise SystemExit(f"reducible polynomial at n={n}")
            if n % 10 == 0:
                print(f"checked through n={n}", flush=True)
    print(f"{args.backend} exact factorization confirmed n = {args.start} through {args.bound}")


if __name__ == "__main__":
    main()
