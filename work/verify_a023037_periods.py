"""Verify Bell-period certificates using exact arithmetic."""

import json
from math import prod
from pathlib import Path

from flint import fmpz, fmpz_mod_poly_ctx


def bell_initial_values(p):
    values = [1]
    binomial_row = [1]
    for _ in range(2 * p - 2):
        values.append(sum(c * b for c, b in zip(binomial_row, values)) % p)
        binomial_row = [
            (a + b) % p for a, b in zip([0] + binomial_row, binomial_row + [0])
        ]
    return values


def check_period(p, factors):
    assert fmpz(p).is_prime()
    period = (p ** p - 1) // (p - 1)
    assert prod(q ** e for q, e in factors) == period
    field = fmpz_mod_poly_ctx(p)
    x = field([0, 1])
    modulus = x ** p - x - 1
    assert x.pow_mod(period, modulus) == field(1)

    bell = bell_initial_values(p)
    for q, _ in factors:
        assert fmpz(q).is_prime(), f"nonprime factor for p={p}: {q}"
        difference = x.pow_mod(period // q, modulus) - 1
        coefficients = [int(c) for c in difference.coeffs()]
        for n in range(p):
            residue = sum(c * bell[n + j] for j, c in enumerate(coefficients)) % p
            if residue:
                print(f"p={p} q={q} witness n={n} residue={residue}", flush=True)
                break
        else:
            raise SystemExit(f"p={p}: unable to exclude period N_p/{q}")
    print(f"Exact least period for p={p} is N_p ({len(factors)} prime factors)", flush=True)


if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("a023037_factors.json").read_text())
    for p, record in records.items():
        check_period(int(p), [(int(q), exponent) for q, exponent in record["factors"]])
