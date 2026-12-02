from math import isqrt

LIMIT = 1_000_000_000
EXPONENT = 7_641_037_251
CONSTANT = 513**2


def odd_prime_sieve(limit):
    flags = bytearray(b'\x01') * ((limit + 1) // 2)
    flags[0] = 0
    for p in range(3, isqrt(limit) + 1, 2):
        if flags[p // 2]:
            start = (p * p) // 2
            flags[start::p] = b'\x00' * ((len(flags) - 1 - start) // p + 1)
    return flags


def scan():
    flags = odd_prime_sieve(LIMIT)
    factors = []
    for i, prime in enumerate(flags):
        p = 2 * i + 1
        if not prime or p % 8 not in (1, 3):
            continue
        if (pow(2, EXPONENT, p) + CONSTANT) % p != 0:
            continue
        multiplicity = 1
        modulus = p * p
        while (pow(2, EXPONENT, modulus) + CONSTANT) % modulus == 0:
            multiplicity += 1
            modulus *= p
        factors.append((p, multiplicity))
        print(f'Prime divisor {p} with multiplicity {multiplicity}', flush=True)
    print(f'Checked {sum(flags) + 1} primes up to {LIMIT}: {factors}')


if __name__ == '__main__':
    scan()
