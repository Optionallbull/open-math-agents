"""Find and verify irreducible reductions of the weighted geometric polynomials."""

from math import isqrt

from sympy.polys.domains import ZZ
from sympy.polys.galoistools import gf_irred_p_ben_or


MAX_DEGREE = 100
PRIME_LIMIT = 20000


def primes(limit):
    out = []
    for candidate in range(2, limit + 1):
        if all(candidate % p for p in out if p <= isqrt(candidate)):
            out.append(candidate)
    return out


def main():
    moduli = primes(PRIME_LIMIT)
    special = {8*k*(k+1) for k in range(1, MAX_DEGREE + 1)}
    verified = []
    for n in range(1, MAX_DEGREE + 1):
        if n in special:
            continue
        coefficients = list(range(n + 1, 0, -1))
        for p in moduli:
            if (n + 1) % p == 0:
                continue
            reduced = [c % p for c in coefficients]
            if gf_irred_p_ben_or(reduced, p, ZZ):
                verified.append((n, p))
                print(n, p, flush=True)
                break
        else:
            raise RuntimeError(f"No irreducibility witness found for degree {n}")
    print(f"Verified {len(verified)} irreducible reductions through degree {MAX_DEGREE}.")
    print(f"Largest chosen modulus: {max(p for _, p in verified)}.")


if __name__ == "__main__":
    main()
