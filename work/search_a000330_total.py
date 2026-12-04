#!/usr/bin/env python3
"""Search square-pyramidal triples by their total centered coordinate."""

from argparse import ArgumentParser
from collections import Counter
from itertools import islice
from math import isqrt, prod
from subprocess import run

from search_a228947_support import is_prime


def centered_power(x):
    return x**3 - x


def small_divisors(n, factors):
    """Enumerate every positive divisor d for which d**3 <= n."""
    divisors = [1]
    for prime, exponent in Counter(factors).items():
        previous = tuple(divisors)
        power = 1
        for _ in range(exponent):
            power *= prime
            if power**3 > n:
                break
            divisors.extend(d * power for d in previous if (d * power)**3 <= n)
    return divisors


def search(target, bound):
    if (bound**3 + bound + 24 * abs(target)) // 24 >= 2**64:
        raise ValueError("factorization exceeds the deterministic primality range")
    next_odd = -bound if bound % 2 else 1 - bound
    totals = iter(range(next_odd, bound + 1, 2))
    tested, divisor_cases = 0, 0
    while block := tuple(islice(totals, 4096)):
        products = [((centered_power(s) - 24 * target) // 24) for s in block]
        zero = next((s for s, p in zip(block, products) if p == 0), None)
        if zero is not None:
            return (-1, 1, zero), tested, divisor_cases
        output = run(
            ["factor"], input="\n".join(str(abs(p)) for p in products) + "\n",
            capture_output=True, text=True, check=True,
        ).stdout.splitlines()
        for s, p, line in zip(block, products, output, strict=True):
            n = abs(p)
            lhs, rhs = line.split(":", maxsplit=1)
            factors = tuple(map(int, rhs.split()))
            if int(lhs) != n or prod(factors) != n or not all(map(is_prime, factors)):
                raise ValueError(f"invalid factorization for total {s}")
            tested += 1
            for divisor in small_divisors(n, factors):
                for a in (divisor, -divisor):
                    divisor_cases += 1
                    total = s - a
                    discriminant = total**2 - 4 * (p // a)
                    if discriminant < 0:
                        continue
                    root = isqrt(discriminant)
                    if root**2 != discriminant or (total + root) % 2:
                        continue
                    b, c = (total + root) // 2, (total - root) // 2
                    centered = (s - 2 * a, s - 2 * b, s - 2 * c)
                    if sum(map(centered_power, centered)) != 24 * target:
                        raise ValueError(f"reconstructed invalid witness {centered}")
                    return centered, tested, divisor_cases
    return None, tested, divisor_cases


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int)
    parser.add_argument("bound", type=int)
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("bound must be positive")
    witness, totals, cases = search(args.target, args.bound)
    print(f"target={args.target} bound={args.bound} totals_tested={totals} divisor_cases={cases}")
    print(f"centered witness={witness}")
    if witness is not None:
        print(f"pyramidal indices={tuple((x - 1) // 2 for x in witness)}")


if __name__ == "__main__":
    main()
