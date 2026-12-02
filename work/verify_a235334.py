from math import isqrt

LIMIT = 10_000_000


def primes_through(bound):
    prime = bytearray(b'\x01') * (bound + 1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(bound) + 1):
        if prime[p]:
            start = p * p
            prime[start::p] = b'\x00' * ((bound - start) // p + 1)
    return [p for p in range(3, bound + 1, 2) if prime[p]]


def sqrt_mod_prime(a, p):
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    odd = p - 1
    powers_of_two = 0
    while odd % 2 == 0:
        powers_of_two += 1
        odd //= 2
    nonresidue = 2
    while pow(nonresidue, (p - 1) // 2, p) == 1:
        nonresidue += 1
    root = pow(a, (odd + 1) // 2, p)
    value = pow(a, odd, p)
    factor = pow(nonresidue, odd, p)
    while value != 1:
        index = 1
        squared = value * value % p
        while squared != 1:
            index += 1
            squared = squared * squared % p
        adjust = pow(factor, 1 << (powers_of_two - index - 1), p)
        root = root * adjust % p
        factor = adjust * adjust % p
        value = value * factor % p
        powers_of_two = index
    return root


rejected = bytearray(LIMIT + 1)
composite = bytearray(LIMIT + 1)
for p in primes_through(isqrt(2 * LIMIT * LIMIT + 1)):
    inverse_two = (p + 1) // 2
    p_squared = p * p
    for sign in (-1, 1):
        residue = (-sign * inverse_two) % p
        root = sqrt_mod_prime(residue, p)
        if root is None:
            continue
        if root * root % p != residue:
            raise RuntimeError(f'Invalid modular root: {p=}, {sign=}')
        for start in (root, p - root):
            for u in range(start, LIMIT + 1, p):
                if rejected[u] or u < 2:
                    continue
                middle = 2 * u * u
                if p_squared > middle + sign:
                    continue
                composite[u] = 1
                factor_sum = p + ((middle - 1) * (middle + 1)) // p
                square_root = isqrt(factor_sum)
                if square_root * square_root != factor_sum:
                    rejected[u] = 1

unresolved = [u for u in range(2, LIMIT + 1) if composite[u] and not rejected[u]]
if unresolved:
    raise RuntimeError(f'Composite cases need a full divisor check: {unresolved}')
count = LIMIT - 1 - sum(rejected)
print(f'Checked 2 <= u <= {LIMIT}; {count} have both factors prime; no composite survivors.')
print(f'Upper n bound: {4 * LIMIT**4 - 1}')
