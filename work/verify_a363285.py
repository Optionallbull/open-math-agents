from math import gcd, isqrt
from pathlib import Path


LAST_INDEX = 1024
UNCERTIFIED = {847}
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def trace(parameter, exponent, modulus):
    value = 2
    following = 2 * parameter
    twos = (exponent & -exponent).bit_length() - 1
    for bit in bin(exponent >> twos)[2:]:
        crossed = (value * following - 2 * parameter) % modulus
        if bit == '0':
            value, following = (value * value - 2) % modulus, crossed
        else:
            value, following = crossed, (following * following - 2) % modulus
    for _ in range(twos):
        value = (value * value - 2) % modulus
    return value


def exclude_composite(candidate, known):
    if (known - 1)**2 > candidate:
        return True
    if (known - 1)**3 <= candidate:
        return False
    quotient = (candidate + 1) // known
    remainder = quotient % known
    for difference in (remainder, remainder - known):
        if abs(difference) >= known:
            continue
        product = (quotient - difference) // known
        if product <= 0:
            continue
        discriminant = difference**2 + 4*product
        root = isqrt(discriminant)
        if root**2 == discriminant and (root + difference) % 2 == 0:
            return False
    return True


def certified_prime(n, t, sign, parameter, odd_factors):
    power = 1 << n
    odd = (1 << t) + sign
    candidate = power * odd - 1
    if candidate < 3 or gcd(parameter**2 - 1, candidate) != 1:
        return False

    order = candidate + 1
    known = power
    if len(set(odd_factors)) != len(odd_factors):
        return False
    for ell in odd_factors:
        if ell < 3 or ell % 2 == 0 or odd % ell:
            return False
        if any(ell % d == 0 for d in range(3, isqrt(ell) + 1, 2)):
            return False
        while odd % ell == 0:
            known *= ell
            odd //= ell

    if trace(parameter, order // 2, candidate) != candidate - 2:
        return False
    if any(gcd(trace(parameter, order // ell, candidate) - 2, candidate) != 1
           for ell in odd_factors):
        return False

    return exclude_composite(candidate, known)


def candidate_k(n, t, sign):
    return (1 << (n + t - 1)) * (((1 << t) + sign) * (1 << n) - 1)


def definitely_nonprime(value):
    if value < 2:
        return True
    if value <= 3:
        return False
    odd = value - 1
    shift = (odd & -odd).bit_length() - 1
    odd >>= shift
    for base in BASES:
        if base >= value:
            break
        if gcd(value, base) != 1:
            return True
        residue = pow(base, odd, value)
        if residue in (1, value - 1):
            continue
        for _ in range(shift - 1):
            residue = residue * residue % value
            if residue == value - 1:
                break
        else:
            return True
    return False


def is_minimum(n, t, sign, k):
    lower_for_composite = (1 << n) * ((1 << (n + 1)) + 1)**2
    if k >= lower_for_composite:
        return False
    for earlier_t in range(1, t + 1):
        for earlier_sign in (-1, 1):
            if (earlier_t, earlier_sign) == (t, sign):
                return True
            predecessor = ((1 << earlier_t) + earlier_sign) * (1 << n) - 1
            if not definitely_nonprime(predecessor):
                return False
    return False


def verify():
    rows = Path(__file__).with_name('a363285-witnesses.tsv').read_text().splitlines()
    expected = [n for n in range(2, LAST_INDEX + 1) if n not in UNCERTIFIED]
    verified = []
    minimum = [0, 1]
    for row in rows:
        if not row or row.startswith('#'):
            continue
        n_text, t_text, x_text, odd_text = row.split()
        n, signed_t, parameter = map(int, (n_text, t_text, x_text))
        if len(verified) >= len(expected) or n != expected[len(verified)] or signed_t == 0:
            raise RuntimeError(f'Unexpected certificate row: {row}')
        t = abs(signed_t)
        sign = 1 if signed_t > 0 else -1
        odd_primes = [] if odd_text == '-' else list(map(int, odd_text.split(',')))
        if not certified_prime(n, t, sign, parameter, odd_primes):
            raise RuntimeError(f'Invalid primality certificate at n={n}')
        k = candidate_k(n, t, sign)
        twos = 1 << (n + t - 1)
        p = k // twos
        sigma_k = (2*twos - 1) * (p + 1)
        if k % (1 << n) or abs(sigma_k - 2*k) != 1 << n:
            raise RuntimeError(f'Invalid divisor-sum witness at n={n}')
        if is_minimum(n, t, sign, k):
            minimum.append(n)
        verified.append(n)

    if verified != expected:
        raise RuntimeError('One or more expected indices were absent')
    print(f'Certified existence for {len(verified) + 2} indices in 0..{LAST_INDEX}; omissions {sorted(UNCERTIFIED)}.')
    print(f'Certified {len(minimum)} minima, of which {sum(n > 61 for n in minimum)} have n > 61; largest index {max(minimum)}.')


if __name__ == '__main__':
    verify()
