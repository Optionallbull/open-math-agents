"""Run the exact finite checks used in the A400171 research note."""

from argparse import ArgumentParser
from math import isqrt


LIMIT = 73


def primes_up_to(limit):
    return [n for n in range(2, limit + 1)
            if all(n % d for d in range(2, isqrt(n) + 1))]


def verify_factor_count_bound():
    """Check the finite part of the bound for at most 15 prime factors."""
    factor_count = 15
    cutoff = 2 ** (factor_count - 1)
    weight = 1
    checked = 0
    for p in primes_up_to(16411):
        if p > LIMIT:
            if weight <= factor_count * p ** (factor_count - 1):
                raise RuntimeError(f"Primorial bound failed at {p}")
            checked += 1
        if p > cutoff:
            print(f"Primorial bound checked at {checked} primes through {p}.")
            return
        weight *= p
    raise RuntimeError("No prime above the Bertrand induction threshold")


def verify_squarefree_omissions(limit):
    """Enumerate omissions whose product permits L(k) <= D(k)."""
    primes = primes_up_to(limit)
    primorial, derivative, logarithm = 1, 0, 0
    weights = []
    admitted = []
    checked = 0

    for i, p in enumerate(primes):
        weight = primorial
        weights.append(weight)
        logarithm += weight
        derivative = derivative * p + primorial
        primorial *= p
        max_omitted = derivative // weight
        removable = [q for q in primes[:i] if q <= max_omitted]
        derivative_terms = [primorial // q for q in removable]

        def search(start, omitted, numerator, log_value):
            nonlocal checked
            checked += 1
            divisor = omitted * log_value
            if numerator >= divisor:
                quotient, remainder = divmod(numerator, divisor)
                if remainder == 0:
                    if quotient != 1:
                        raise RuntimeError(
                            f"Squarefree counterexample: {primorial // omitted}, quotient {quotient}"
                        )
                    admitted.append(primorial // omitted)
            for j in range(start, len(removable)):
                new_omitted = omitted * removable[j]
                if new_omitted > max_omitted:
                    break
                search(j + 1, new_omitted, numerator - derivative_terms[j], log_value - weights[j])

        search(0, 1, derivative, logarithm)

    print(f"All {checked} squarefree omission candidates checked through {primes[-1]}.")
    print(f"Admitted squarefree inputs (all with quotient 1): {sorted(admitted)}.")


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
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--squarefree-through", type=int, metavar="LIMIT")
    args = parser.parse_args()
    if args.squarefree_through is None:
        verify_factor_count_bound()
        verify()
    elif args.squarefree_through < 2:
        parser.error("--squarefree-through must be at least 2")
    else:
        verify_squarefree_omissions(args.squarefree_through)
