from math import isqrt


def valuation(n, p):
    exponent = 0
    while n % p == 0:
        exponent += 1
        n //= p
    return exponent


def choose_3p_p_mod(p, modulus):
    # The factor indexed by p is 3. All other denominators are units.
    numerator = denominator = 1
    for i in range(1, p):
        numerator = numerator * (2 * p + i) % modulus
        denominator = denominator * i % modulus
    return 3 * numerator * pow(denominator, -1, modulus) % modulus


if __name__ == "__main__":
    for p in (16843, 2124679):
        assert all(p % i for i in range(2, isqrt(p) + 1))
        modulus = p ** 6
        residue = choose_3p_p_mod(p, modulus)
        difference = (residue - 3) % modulus
        assert difference != 0
        print(f"p={p} modulus={modulus} residue={residue} valuation={valuation(difference, p)}")
