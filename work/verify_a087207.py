from math import isqrt


def primes_through(limit):
    flags = bytearray(b'\x01') * (limit + 1)
    flags[:2] = b'\x00\x00'
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = b'\x00' * ((limit - start) // p + 1)
    return [p for p in range(2, limit + 1) if flags[p]]


def verify():
    primes = primes_through(65_537)
    for exponent, expected in ((1, 2), (2, 3), (4, 7), (8, 55), (16, 6543)):
        fermat_prime = (1 << exponent) + 1
        if primes[expected - 1] != fermat_prime:
            raise RuntimeError(f'Unexpected index for {fermat_prime}')

    small_factors = (5, 13, 37, 109)
    if not all(p in primes and ((1 << 54) + 1) % p == 0 for p in small_factors):
        raise RuntimeError('The certificate for exponent 54 failed')

    q = 251_369_809
    if any(q % p == 0 for p in primes if p <= isqrt(q)):
        raise RuntimeError('The proposed divisor is composite')
    remaining = (1 << 6542) + 1
    for factor in (5, q):
        if remaining % factor != 0:
            raise RuntimeError(f'Missing divisor {factor}')
        while remaining % factor == 0:
            remaining //= factor
    if remaining <= 1:
        raise RuntimeError('The quotient must contain a third distinct prime')
    print(f'Fermat prime indices verified. The remaining quotient has {remaining.bit_length()} bits.')

    if primes[20] != 73 or primes[6] != 17 or primes[6206] != 61_681:
        raise RuntimeError('Incorrect prime index in the spacing-three calculation')
    if 17 * 61_681 != (1 << 20) + 1 or 6207 - 7 != 8 * 5**2 * 31:
        raise RuntimeError('Incorrect factorization in the spacing-three calculation')
    print('Spacing-three arithmetic verified: index gap 6200, odd part 775.')


if __name__ == '__main__':
    verify()
