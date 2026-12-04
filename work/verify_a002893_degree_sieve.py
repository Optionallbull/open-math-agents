#!/usr/bin/env python3
"""Certify irreducibility via exact modular factor-degree exclusions."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from math import comb, gcd

from sympy import Poly, Symbol, primerange


X = Symbol("x")


@cache
def digit_factors(p, digit):
    coefficients = [comb(digit, k)**2 * comb(2*k, k) % p
                    for k in range(digit + 1)]
    polynomial = Poly.from_list(coefficients[::-1], X, modulus=p)
    _, factors = polynomial.factor_list()
    return polynomial.degree(), tuple((f.degree(), e) for f, e in factors)


def subset_degrees(counts, bound):
    bits = 1
    mask = (1 << (bound + 1)) - 1
    for degree, count in counts.items():
        block = 1
        while count:
            take = min(block, count)
            bits = (bits | (bits << (degree * take))) & mask
            count -= take
            block *= 2
    return bits


@cache
def factorial_valuations(p, bound):
    result = [0]
    for k in range(1, 2 * bound + 1):
        value, exponent = k, 0
        while value % p == 0:
            value //= p
            exponent += 1
        result.append(result[-1] + exponent)
    return result


def add_positive_slope_lengths(counts, n, start, valuations):
    # The horizontal part ends at the degree of the reduction of g_n.
    vertices = [(start, 0)]
    for k in range(start + 1, n + 1):
        v = 2 * valuations[n] - 4 * valuations[k] - 2 * valuations[n-k] + valuations[2*k]
        while len(vertices) > 1:
            (i, u), (j, w) = vertices[-2:]
            if (w-u)*(k-j) < (v-w)*(j-i):
                break
            vertices.pop()
        vertices.append((k, v))
    for (i, u), (j, v) in zip(vertices, vertices[1:]):
        steps = gcd(j-i, v-u)
        counts[(j-i)//steps] += steps


def possible_modular_degrees(n, p, bound):
    counts = Counter()
    digit_weight, remaining, nonzero_degree = 1, n, 0
    while remaining:
        remaining, digit = divmod(remaining, p)
        degree, factors = digit_factors(p, digit)
        nonzero_degree += degree * digit_weight
        for d, e in factors:
            counts[d] += e * digit_weight
        digit_weight *= p
    if nonzero_degree != n:
        add_positive_slope_lengths(counts, n, nonzero_degree, factorial_valuations(p, bound))
    return subset_degrees(counts, n // 2)


def certificate(n, primes, bound):
    # The 2-adic Newton polygon restricts degrees to binary submasks of n.
    candidates = subset_degrees(
        {1 << i: 1 for i in range(n.bit_length()) if n & (1 << i)}, n // 2,
    )
    for p in primes:
        if candidates == 1:
            return True
        candidates &= possible_modular_degrees(n, p, bound)
    return candidates == 1


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=int, default=251)
    parser.add_argument("--stop", type=int, default=4000)
    parser.add_argument("--prime-limit", type=int, default=97)
    args = parser.parse_args()
    if not 1 <= args.start <= args.stop or args.prime_limit < 3:
        parser.error("require 1 <= start <= stop and prime-limit >= 3")
    primes = list(primerange(3, args.prime_limit + 1))
    certified = [n for n in range(args.start, args.stop + 1) if certificate(n, primes, args.stop)]
    print(f"certified {len(certified)} of {args.stop - args.start + 1} degrees")
    print("degrees:", *certified)


if __name__ == "__main__":
    main()
