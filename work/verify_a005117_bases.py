import argparse
from math import isqrt

from flint import fmpz


def squarefree_digits(count):
    digits = []
    value = 1
    while len(digits) < count:
        if all(value % (j * j) for j in range(2, isqrt(value) + 1)):
            digits.append(value)
        value += 1
    return digits


def evaluate(digits, base):
    value = 0
    for digit in reversed(digits):
        value = value * base + digit
    return fmpz(value)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", nargs="?", default=100, type=int)
    parser.add_argument("--start", default=2, type=int)
    args = parser.parse_args()
    if not 2 <= args.start <= args.limit:
        parser.error("require 2 <= start <= limit")

    digits = squarefree_digits(args.limit)
    worst = (0, 1, 0)
    failed = []
    for n in range(args.start, args.limit + 1):
        upper = (n + 3) * (n + 4)
        for base in range(digits[n - 1] + 1, upper + 1):
            prime = evaluate(digits[:n], base)
            if prime.is_prime():
                print(f"n={n} base={base} prime={prime}", flush=True)
                if base * worst[1] > worst[0] * upper:
                    worst = (base, upper, n)
                break
        else:
            failed.append(n)
    if failed:
        raise SystemExit(f"no eligible prime base for lengths {failed}")
    print(f"Checked lengths {args.start}..{args.limit}; largest base/bound={worst[0]}/{worst[1]} at n={worst[2]}")
