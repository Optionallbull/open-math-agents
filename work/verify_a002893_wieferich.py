#!/usr/bin/env python3
"""Exact certificates for two exceptional prime bases in A002893."""

from argparse import ArgumentParser
from math import comb, isqrt


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def horner(coefficients, x, modulus):
    value = 0
    for coefficient in coefficients:
        value = (value * x + coefficient) % modulus
    return value


def verify(p, q, expected, exponent_bound):
    # Require a unit leading coefficient at p, then certify the shifted constant.
    assert prime(p) and prime(q)
    assert pow(2, p - 1, p * p) == 1
    modulus = p**3
    t = -pow(2, -1, modulus) % modulus
    coefficients = [comb(p, k)**2 * comb(2*k, k) for k in range(p + 1)]
    assert coefficients[-1] % modulus == 2
    prime_degree_constant = horner(reversed(coefficients), t, modulus)
    assert prime_degree_constant == p*p * expected and 0 < expected < p

    # The monic reciprocal of g_p has no root modulo q.
    reduced = [c % q for c in coefficients]
    assert all(horner(reduced, x, q) for x in range(q))

    # For every a >= 2 the same formula gives g_(p^a)(t) modulo p^3.
    interior = sum(
        comb(2*m, m) * pow(m, -2, p) * pow(t, m, p)
        for m in range(1, (p + 1) // 2)
    ) % p
    higher_degree_constant = (1 + 2 * pow(t, p*p, modulus) + p*p * interior) % modulus
    assert higher_degree_constant == p*p * expected

    # A proper factor degree would need to be a subset of the binary digits.
    degree = p
    for exponent in range(2, exponent_bound + 1):
        small_factor_degree = degree
        degree *= p
        assert small_factor_degree & degree != small_factor_degree, (p, exponent)

    print(f"p={p}: no root modulo {q}; shifted constant / p^2 = {expected} mod p")
    print(f"p={p}: binary obstruction verified for exponents 2 through {exponent_bound}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--exponent-bound", type=int, default=65536)
    args = parser.parse_args()
    if args.exponent_bound < 2:
        parser.error("--exponent-bound must be at least 2")
    verify(1093, 83, 580, args.exponent_bound)
    verify(3511, 103, 1120, args.exponent_bound)


if __name__ == "__main__":
    main()
