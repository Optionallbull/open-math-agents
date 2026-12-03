import argparse
import math


def choose_parameters(n):
    if n == 0:
        return None
    for j in range(10000):
        estimate = math.log2(9 * (n - 0.5)) + j * math.log2(1.5)
        for r in {max(1, math.floor(estimate)), max(1, math.ceil(estimate))}:
            numerator = ((1 << r) - 6) * (1 << j)
            denominator = 9 * 3**j
            if (n - 1) * denominator <= numerator < n * denominator:
                return r, j
    raise RuntimeError(f"No parameters found for n={n}")


def discrete_log_base_four(target, exponent):
    modulus = 3**exponent
    if target % 3 != 1:
        raise ValueError("Target is not 1 modulo 3")
    q = 0
    for level in range(1, exponent):
        next_modulus = 3 ** (level + 1)
        place = 3 ** (level - 1)
        for digit in range(3):
            candidate = q + digit * place
            if pow(4, candidate, next_modulus) == target % next_modulus:
                q = candidate
                break
        else:
            raise RuntimeError(f"Discrete-log lift failed at level {level}")
    if pow(4, q, modulus) != target % modulus:
        raise RuntimeError("Discrete-log verification failed")
    return q


def construct_witness(n):
    if n == 0:
        return 1, 0, 0, None
    r, j = choose_parameters(n)
    exponents = [0, r] + [1] * j
    odd_steps = len(exponents)

    cumulative = 0
    constant = 0
    for index, exponent in enumerate(exponents, start=1):
        cumulative += exponent
        constant = (1 << exponent) * constant + 3 ** (index - 1)

    modulus = 3**odd_steps
    target = constant * pow(pow(2, cumulative, modulus), -1, modulus) % modulus
    q = discrete_log_base_four(target, odd_steps)
    order = 3 ** (odd_steps - 1)

    while True:
        starting_exponent = 2 * q
        value = 1 << starting_exponent
        values = []
        legal = True
        for exponent in exponents:
            value <<= exponent
            if value <= 4 or (value - 1) % 3 != 0:
                legal = False
                break
            value = (value - 1) // 3
            if value <= 1 or value % 2 == 0:
                legal = False
                break
            values.append(value)
        if legal:
            return value, r, j, starting_exponent
        q += order


def stopping_counts(value):
    halvings = 0
    triplings = 0
    while value != 1:
        if value % 2 == 0:
            value //= 2
            halvings += 1
        else:
            value = 3 * value + 1
            triplings += 1
    return halvings, triplings


def verify(limit):
    largest_bits = 0
    largest_j = 0
    for n in range(limit + 1):
        witness, r, j, starting_exponent = construct_witness(n)
        halvings, triplings = stopping_counts(witness)
        result = (1 << halvings) // 3**triplings - witness
        if result != n:
            raise RuntimeError(
                f"Failed n={n}: witness={witness}, h={halvings}, "
                f"t={triplings}, result={result}"
            )
        largest_bits = max(largest_bits, witness.bit_length())
        largest_j = max(largest_j, j or 0)
    print(
        f"Verified n=0..{limit}; largest witness has {largest_bits} bits; "
        f"largest j={largest_j}"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=20)
    verify(parser.parse_args().limit)
