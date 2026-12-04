"""Count primes of the form k*k-2 with exact FLINT primality checks."""

import argparse

from flint import fmpz


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("bound", nargs="?", type=int, default=50_000_000)
    args = parser.parse_args()
    if args.bound < 2:
        parser.error("bound must be at least two")

    previous = 2
    count = 1
    largest_gap = 0
    first_gap = (2, 2)
    checkpoint = 10
    for k in range(3, args.bound + 1, 2):
        if k > checkpoint:
            print(f"k <= {checkpoint}: {count} primes", flush=True)
            checkpoint *= 10
        if not fmpz(k * k - 2).is_prime():
            continue
        count += 1
        gap = k - previous
        if gap > largest_gap:
            largest_gap = gap
            first_gap = (previous, k)
        previous = k

    print(f"k <= {args.bound}: {count} primes, last k={previous}")
    print(f"Largest completed gap={largest_gap}, first endpoints={first_gap}")
