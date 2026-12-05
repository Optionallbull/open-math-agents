"""Construct exponents with no symmetric prime pair at bounded offsets."""

from math import isqrt, lcm


def smallest_factors(limit):
    factors = list(range(limit + 1))
    for prime in range(2, isqrt(limit) + 1):
        if factors[prime] != prime:
            continue
        for multiple in range(prime * prime, limit + 1, prime):
            if factors[multiple] == multiple:
                factors[multiple] = prime
    return factors


def largest_prime_factor(value, factors):
    while factors[value] != value:
        value //= factors[value]
    return value


def divisors_for_offsets(bound, factors, choose_endpoint):
    yield 1, 1, 3
    yield 3, 1, 5
    for offset in range(5, bound + 1, 2):
        below, above = offset - 2, offset + 2
        if factors[below] != below:
            yield offset, -1, factors[below]
        elif factors[above] != above:
            yield offset, 1, factors[above]
        elif choose_endpoint and (
            largest_prime_factor(above - 1, factors)
            < largest_prime_factor(below - 1, factors)
        ):
            yield offset, 1, above
        else:
            yield offset, -1, below


def order_of_two(prime, factors):
    order = remaining = prime - 1
    while remaining > 1:
        divisor = factors[remaining]
        while order % divisor == 0 and pow(2, order // divisor, prime) == 1:
            order //= divisor
        while remaining % divisor == 0:
            remaining //= divisor
    return order


def verify(bound, factors, choose_endpoint):
    primes = {prime for _, _, prime in divisors_for_offsets(bound, factors, choose_endpoint)}
    period = 1
    for prime in sorted(primes):
        if prime < 3 or factors[prime] != prime:
            raise ArithmeticError(f"Divisor {prime} should be an odd prime")
        period = lcm(period, order_of_two(prime, factors))
    exponent = 1 + (bound + 1) * period
    residues = {prime: pow(2, exponent % (prime - 1), prime) for prime in primes}
    for offset, sign, prime in divisors_for_offsets(bound, factors, choose_endpoint):
        if (residues[prime] + sign * offset) % prime != 0:
            raise ArithmeticError(f"Offset {offset} was not excluded")
    # This inequality ensures 2^exponent - bound exceeds every divisor.
    if exponent < bound + 2 or max(primes) > bound + 2:
        raise ArithmeticError("Divisor might not be proper")
    large_primes = sum(prime > isqrt(bound + 2) for prime in primes)
    return len(primes), large_primes, period.bit_length(), exponent.bit_length()


if __name__ == "__main__":
    bounds = (1000, 10_000, 100_000, 1_000_000, 2_000_000)
    factors = smallest_factors(max(bounds) + 2)
    print("bound,selection,divisors,divisors_above_sqrt,period_bits,exponent_bits")
    for bound in bounds:
        for selection, choose_endpoint in (("lower", False), ("smoother", True)):
            divisors, large, period, exponent = verify(bound, factors, choose_endpoint)
            print(f"{bound},{selection},{divisors},{large},{period},{exponent}")
