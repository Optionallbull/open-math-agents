import argparse
from math import isqrt

from flint import fmpz_mod_poly_ctx


def primes_below(bound):
    prime = bytearray(b"\x01") * bound
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(bound - 1) + 1):
        if prime[p]:
            first = p * p
            prime[first:bound:p] = b"\x00" * ((bound - 1 - first) // p + 1)
    return [p for p in range(2, bound) if prime[p]]


def schroeder_numbers(limit):
    numbers = [1, 2]
    for n in range(2, limit + 1):
        numerator = 3 * (2 * n - 1) * numbers[-1] - (n - 2) * numbers[-2]
        value, remainder = divmod(numerator, n + 1)
        assert remainder == 0
        numbers.append(value)
    return numbers


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("start", nargs="?", type=int, default=701)
    parser.add_argument("limit", nargs="?", type=int, default=720)
    args = parser.parse_args()
    if not 3 <= args.start <= args.limit:
        parser.error("require 3 <= start <= limit")

    numbers = schroeder_numbers(args.limit)
    primes = primes_below(args.limit * (args.limit + 1))
    for n in range(args.start, args.limit + 1):
        coefficients = numbers[n::-1]
        for p in primes:
            if p >= n * (n + 1):
                raise SystemExit(f"No witness for degree {n}")
            if coefficients[0] % p == 0:
                continue
            polynomial = fmpz_mod_poly_ctx(p)([x % p for x in coefficients])
            if polynomial.is_irreducible():
                print(f"n={n} least prime={p}", flush=True)
                break
        else:
            raise SystemExit(f"No witness for degree {n}")
