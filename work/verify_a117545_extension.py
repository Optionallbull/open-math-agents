"""Extend the cyclotomic scan past certified lower bounds."""

from argparse import ArgumentParser

from flint import fmpz

from verify_a117545_cyclotomic import cyclotomic_value, mobius_terms


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--after", type=int, default=400)
    parser.add_argument("--through", type=int, default=1200)
    parser.add_argument("--proof-bits", type=int, default=2500)
    parser.add_argument("bases", type=int, nargs="+")
    args = parser.parse_args()
    if not (0 <= args.after < args.through and args.proof_bits >= 0):
        parser.error("require 0 <= after < through and nonnegative proof-bits")
    if any(base < 2 for base in args.bases):
        parser.error("bases must be at least 2")

    formulas = [(k, mobius_terms(k)) for k in range(args.after + 1, args.through + 1)]
    print("base,index,bits,status", flush=True)
    for n in args.bases:
        base = fmpz(n)
        composites = 0
        for index, terms in formulas:
            value = cyclotomic_value(base, terms)
            if not value.is_probable_prime():
                composites += 1
                continue
            bits = value.bit_length()
            if bits > args.proof_bits:
                print(f"{n},{index},{bits},unproved", flush=True)
            elif value.is_prime():
                print(f"{n},{index},{bits},prime", flush=True)
            else:
                composites += 1
        print(f"{n},0,0,composites={composites}", flush=True)


if __name__ == "__main__":
    main()
