"""Verify the least prime cyclotomic value within a finite index range."""

from argparse import ArgumentParser
from math import prod

from flint import fmpz


def mobius_terms(index):
    """Return the positive and negative exponents in the Möbius formula."""
    remaining = index
    prime_factors = []
    divisor = 2
    while divisor * divisor <= remaining:
        if remaining % divisor == 0:
            prime_factors.append(divisor)
            while remaining % divisor == 0:
                remaining //= divisor
        divisor += 1
    if remaining > 1:
        prime_factors.append(remaining)
    terms = [(index, 1)]
    for prime in prime_factors:
        terms += [(exponent // prime, -sign) for exponent, sign in terms]
    return (
        [exponent for exponent, sign in terms if sign == 1],
        [exponent for exponent, sign in terms if sign == -1],
    )


def cyclotomic_value(base, terms):
    positive, negative = terms
    numerator = prod(base**exponent - 1 for exponent in positive)
    denominator = prod(base**exponent - 1 for exponent in negative)
    value, remainder = divmod(numerator, denominator)
    if remainder:
        raise ArithmeticError("Cyclotomic evaluation failed exact division")
    return value


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("first", type=int, nargs="?", default=2049)
    parser.add_argument("last", type=int, nargs="?", default=4096)
    parser.add_argument("max_index", type=int, nargs="?", default=200)
    parser.add_argument("--after", type=int, default=0, help="skip indices already checked")
    parser.add_argument("--bases", type=int, nargs="+", help="check these bases instead of the interval")
    args = parser.parse_args()
    if not (2 <= args.first <= args.last and 0 <= args.after < args.max_index):
        parser.error("require 2 <= first <= last and 0 <= after < max_index")
    bases = args.bases if args.bases is not None else range(args.first, args.last + 1)
    if any(base < 2 for base in bases):
        parser.error("bases must be at least 2")

    formulas = [(index, mobius_terms(index)) for index in range(args.after + 1, args.max_index + 1)]
    print("base,least_index,prime_bits", flush=True)
    for n in bases:
        base = fmpz(n)
        for index, terms in formulas:
            value = cyclotomic_value(base, terms)
            if value.is_prime():
                print(f"{n},{index},{value.bit_length()}", flush=True)
                break
        else:
            print(f"{n},0,0", flush=True)


if __name__ == "__main__":
    main()
