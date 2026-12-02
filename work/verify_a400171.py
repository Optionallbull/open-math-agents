"""Verify the conjecture for all admissible k with largest prime at most 73."""

from math import isqrt


LIMIT = 73


def primes_up_to(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def verify():
    primes = primes_up_to(LIMIT)
    weights = [1]
    for p in primes:
        weights.append(weights[-1] * p)

    squarefree_admitted = []
    squarefree_checked = 0
    equality_checked = 0

    def squarefree(j, k, derivative, logarithm):
        nonlocal squarefree_checked
        for i in range(j, len(primes)):
            p = primes[i]
            new_k = k * p
            new_derivative = derivative * p + k
            new_logarithm = logarithm + weights[i]
            squarefree_checked += 1
            quotient, remainder = divmod(new_derivative, new_logarithm)
            if remainder == 0:
                if quotient != 1:
                    raise RuntimeError(f"Squarefree counterexample: {new_k}, quotient {quotient}")
                squarefree_admitted.append(new_k)
            squarefree(i + 1, new_k, new_derivative, new_logarithm)

    def equality(j, k, derivative, logarithm, repeated, top):
        nonlocal equality_checked
        # An equality input with largest prime p has D(k) < p*W_p and
        # D(k) >= k/p. The current product divides the final input.
        pmax = primes[top]
        if k >= pmax * weights[top + 1]:
            return
        p = primes[j]
        weight = weights[j]
        # L modulo p depends only on the current prefix and exponent.
        # A repeated p needs residue zero; a simple p needs it nonzero.
        repeat = (-logarithm * inverses[j]) % p
        if j < top:
            equality(j + 1, k, derivative, logarithm, repeated, top)
        exponents = []
        if repeat != 1:
            exponents.append(1)
        if repeat >= 2:
            exponents.append(repeat)
        for e in exponents:
            has_repeat = repeated or e > 1
            if j == top and not has_repeat:
                continue
            power = p ** (e - 1)
            new_k = p * power * k
            new_derivative = power * (p * derivative + e * k)
            new_logarithm = logarithm + e * weight
            if j == top:
                equality_checked += 1
                if new_derivative == new_logarithm:
                    raise RuntimeError(f"Nonsquarefree counterexample: {new_k}")
            else:
                equality(j + 1, new_k, new_derivative, new_logarithm, has_repeat, top)

    inverses = [pow(weights[i], -1, p) for i, p in enumerate(primes)]
    squarefree(0, 1, 0, 0)
    for top in range(len(primes)):
        equality(0, 1, 0, 0, False, top)

    print(f"All {squarefree_checked} nontrivial squarefree supports checked.")
    print(f"Admitted squarefree inputs (all with quotient 1): {sorted(squarefree_admitted)}.")
    print(f"All {equality_checked} nonsquarefree candidates surviving the prefix sieve checked.")


if __name__ == "__main__":
    verify()
