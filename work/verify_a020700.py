"""Search the prime-linear subfamily for consecutive prime-factor-sum matches."""

import argparse
from math import isqrt, prod

from flint import fmpz


def prime_sieve(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p * p:limit + 1:p] = b"\x00" * ((limit - p * p) // p + 1)
    return prime


def factor_sum(value):
    factors = fmpz(value).factor()
    assert prod(f ** e for f, e in factors) == value
    assert all(f.is_prime() for f, _ in factors)
    return sum(int(f) * e for f, e in factors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=2000000)
    parser.add_argument("--start", type=int, default=0)
    args = parser.parse_args()
    if not 0 <= args.start <= args.limit:
        parser.error("require 0 <= start <= limit")

    prime = prime_sieve(6 * args.limit + 5)
    candidates = 0
    four_prime_count = 0
    composite_count = 0
    last_t = None
    last_k = None
    for t in range(args.start, args.limit + 1):
        p, q = 4 * t + 3, 6 * t + 5
        if not prime[p] or not prime[q]:
            continue
        candidates += 1
        r = 24 * t ** 2 + 44 * t + 21
        s = 24 * t ** 2 + 42 * t + 19
        r_prime, s_prime = fmpz(r).is_prime(), fmpz(s).is_prime()
        if r_prime != s_prime:
            # For these inputs a prime has deficiency zero and a composite has positive deficiency.
            continue
        if r_prime:
            sum_r, sum_s = r, s
            four_prime_count += 1
        else:
            sum_r, sum_s = factor_sum(r), factor_sum(s)
            if r - sum_r != s - sum_s:
                continue
            composite_count += 1
            print(f"Composite match t={t}, r={r}, s={s}")

        k = 3 * p * r
        assert 2 * q * s == k + 1
        assert 3 + p + sum_r == 1 + 2 + q + sum_s
        last_t, last_k = t, k
    print(f"{args.start} <= t <= {args.limit}: {candidates} prime-linear candidates")
    print(f"{four_prime_count} four-prime matches, {composite_count} composite matches")
    print(f"Last match t={last_t}, k={last_k}")
