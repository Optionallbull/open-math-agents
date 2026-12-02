"""Verify the small-cofactor exclusion for OEIS A108866."""

from fractions import Fraction
from math import isqrt

from verify_a166944 import exact_prime_factors


COFACTOR_LIMIT = 50
AUDIT_PRIME_LIMIT = 257


def rational_values(limit):
    total = Fraction(0)
    values = [total]
    for k in range(1, limit + 1):
        total += Fraction(1 << k, k)
        values.append(total - Fraction(2, k))
    return values


def remove_powers(value, weight, p):
    while value % p == 0:
        value //= p
        weight //= p
    return value, weight


def audit_congruence(values):
    checks = 0
    for p in range(5, AUDIT_PRIME_LIMIT + 1, 2):
        if any(p % d == 0 for d in range(3, isqrt(p) + 1, 2)):
            continue
        extra_scale = 1
        while extra_scale * p <= COFACTOR_LIMIT:
            extra_scale *= p
        modulus = p**3 * extra_scale
        powers = (p, p*p) if p <= 17 else (p,)
        for step in powers:
            scale = step * extra_scale
            scaled_sum = 0
            power_of_two = 1
            for j in range(1, COFACTOR_LIMIT * step + 1):
                power_of_two = 2 * power_of_two % modulus
                unit, weight = remove_powers(j, scale, p)
                scaled_inverse = weight * pow(unit, -1, modulus)
                scaled_sum = (scaled_sum + power_of_two * scaled_inverse) % modulus
                if j % step == 0:
                    k = j // step
                    residue = (scaled_sum - 2 * scaled_inverse) % modulus
                    expected = extra_scale * values[k]
                    if residue != expected.numerator * pow(expected.denominator, -1, modulus) % modulus:
                        raise RuntimeError(f"Congruence fails for k={k}, p={p}, step={step}")
                    checks += 1
    return checks


def main():
    values = rational_values(COFACTOR_LIMIT)
    cubes = []
    for k in range(2, COFACTOR_LIMIT + 1):
        for p, exponent in exact_prime_factors(values[k].numerator).items():
            if p >= 5 and exponent >= 3:
                cubes.append((k, p, exponent))
    if any(k % p for k, p, _ in cubes):
        raise RuntimeError(f"At least one candidate has a p-free cofactor: {cubes}")
    if values[6].numerator % 36 == 0:
        raise RuntimeError("The direct n=6 check fails")
    print(f"Certified all {COFACTOR_LIMIT - 1} factorizations. Prime cubes for p >= 5: {cubes}.")
    print(f"Independently checked {audit_congruence(values)} prime/cofactor congruences.")
    print(f"Direct n=6 numerator: {values[6].numerator}.")


if __name__ == "__main__":
    main()
