"""Check the finite conditions for Apéry irreducibility at degrees m*p^r."""

from flint import fmpz, fmpz_mod_poly_ctx

from verify_a005259 import reciprocal_coefficients


def remainders(coefficients, p):
    ring = fmpz_mod_poly_ctx(p * p)
    modulus = ring(coefficients)
    power = ring([0, 1])
    for _ in range(modulus.degree()):
        power = power.pow_mod(p, modulus)
        value = ring(0)
        for coefficient in reversed(coefficients):
            value = (value * power + coefficient) % modulus
        yield value


if __name__ == "__main__":
    primes = [p for p in range(3, 98, 2) if fmpz(p).is_prime()]
    families = 0
    for m in range(3, 13):
        coefficients = reciprocal_coefficients(m)
        witnesses = []
        for p in primes:
            if fmpz_mod_poly_ctx(p)(coefficients).is_irreducible() and all(remainders(coefficients, p)):
                witnesses.append(p)
        families += len(witnesses)
        print(f"m={m}: {', '.join(map(str, witnesses))}")
    print(f"{families} certified pairs (m,p)")
