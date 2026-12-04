#!/usr/bin/env python3
"""Check exact arithmetic premises of the A002893 Frobenius lifting criterion."""

from math import comb, isqrt

from sympy import Poly, Symbol


def coefficients(n):
    return [comb(n, k)**2 * comb(2*k, k) for k in range(n + 1)]


def multiply_mod(left, right, monic, modulus):
    degree = len(monic) - 1
    result = [0] * (2*degree - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i+j] += a*b
    for i in range(len(result) - 1, degree - 1, -1):
        leading = result[i] % modulus
        for j in range(degree):
            result[i-degree+j] -= leading * monic[j]
    return [c % modulus for c in result[:degree]]


def power_mod(base, exponent, monic, modulus):
    result = [1] + [0] * (len(base) - 1)
    while exponent:
        if exponent % 2:
            result = multiply_mod(result, base, monic, modulus)
        exponent //= 2
        if exponent:
            base = multiply_mod(base, base, monic, modulus)
    return result


def verify(m, p, expected_norm_test):
    assert p > 2 and all(p % d for d in range(2, isqrt(p) + 1))
    c = coefficients(m)
    assert c[-1] % p
    x = Symbol("x")
    assert Poly.from_list(c[::-1], x, modulus=p).is_irreducible
    modulus = p*p
    leading_inverse = pow(c[-1], -1, modulus)
    monic = [a * leading_inverse % modulus for a in c]
    generator = [0, 1] + [0] * (m - 2)
    powered = power_mod(generator, p**m, monic, modulus)
    difference = [(a - b) % modulus for a, b in zip(powered, generator, strict=True)]
    assert any(difference) and all(d % p == 0 for d in difference)
    norm_test = pow(c[-1], p-1, modulus) != 1
    assert norm_test == expected_norm_test

    # Cross-check coefficient compression directly at the small degrees.
    degree = m*p
    while degree <= 400:
        step = degree // m
        actual = coefficients(degree)
        assert all(
            a % modulus == (c[k//step] % modulus if k % step == 0 else 0)
            for k, a in enumerate(actual)
        )
        degree *= p

    print(f"m={m} p={p}: (T^(p^m)-T)/p mod p = {[d//p for d in difference]}; "
          f"norm detects obstruction: {norm_test}")


if __name__ == "__main__":
    for seed in [(3, 11, True), (4, 17, True), (5, 13, True),
                 (3, 46457, False), (11, 14081, False)]:
        verify(*seed)
