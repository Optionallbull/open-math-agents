"""Verify the stored short shifted-prime factorizations of n!."""

import argparse
import json
from math import factorial, gcd, isqrt, prod
from pathlib import Path


EXPECTED = [n for n in range(251, 301) if n != 275]
BALANCED_INDICES = list(range(301, 401))


def primes_through(limit):
    return [k for k in range(2, limit + 1)
            if all(k % d for d in range(2, isqrt(k) + 1))]


PRIME_BASES = primes_through(999)


def valuation(n, p):
    total = 0
    while n:
        n //= p
        total += n
    return total


def pocklington(m, factors):
    # Select entire prime powers until their product exceeds sqrt(m).
    selected = []
    known = 1
    for p, power in sorted(factors, key=lambda entry: entry[1], reverse=True):
        known *= power
        selected.append(p)
        if known * known > m:
            break
    if known * known <= m or (m - 1) % known:
        raise RuntimeError(f"Insufficient factored part for {m}")

    missing = set(selected)
    bases = {}
    # Because these candidates are 1 modulo many small primes, trying
    # those primes first can make the quadratic nonresidue search slow.
    # Order affects witness discovery only; all checks below are exact.
    for a in sorted(PRIME_BASES, key=lambda a: ((m - 1) % a == 0, a)):
        if pow(a, m - 1, m) != 1:
            raise RuntimeError(f"Fermat witness for compositeness of {m}: {a}")
        for p in sorted(missing):
            if gcd(pow(a, (m - 1) // p, m) - 1, m) == 1:
                bases[p] = a
                missing.remove(p)
        if not missing:
            return [m, known, sorted(bases.items())]
    raise RuntimeError(f"Missing Pocklington witnesses for {m}: {missing}")


def verify(path, expected, balanced=False):
    checked = []
    first = None
    for line in path.read_text().splitlines():
        fields = line.split()
        if not fields or fields[0].startswith('#'):
            continue
        n, *exponents = map(int, fields)
        if len(checked) >= len(expected) or n != expected[len(checked)]:
            raise RuntimeError(f"Unexpected row for n={n}")
        primes = primes_through(n)
        totals = [valuation(n, p) for p in primes]
        if len(exponents) != len(primes) or any(
            not 0 <= a <= total for a, total in zip(exponents, totals)
        ):
            raise RuntimeError(f"Invalid exponent vector for n={n}")
        remaining = [total - a for total, a in zip(totals, exponents)]
        left = [(p, p**a) for p, a in zip(primes, exponents) if a]
        right = [(p, p**a) for p, a in zip(primes, remaining) if a]
        x, y = (prod(power for _, power in part) for part in (left, right))
        target = factorial(n)
        if x == y or x * y != target or (x + y + 1)**3 > target**2:
            raise RuntimeError(f"Invalid short factorization for n={n}")
        if balanced and max(x, y)**2 > 2 * target:
            raise RuntimeError(f"Invalid balance bound for n={n}")
        p_cert = pocklington(x + 1, left)
        q_cert = pocklington(y + 1, right)
        if first is None:
            first = [n, target, p_cert, q_cert]
        checked.append(n)
    if checked != expected:
        raise RuntimeError("One or more certificate rows are missing")
    print(f"Verified {len(checked)} short pairs and {2 * len(checked)} prime certificates.")
    return first


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--show-first", action="store_true")
    parser.add_argument("--balanced", action="store_true")
    args = parser.parse_args()
    name = "a055487-balanced.tsv" if args.balanced else "a055487-witnesses.tsv"
    expected = BALANCED_INDICES if args.balanced else EXPECTED
    first = verify(Path(__file__).with_name(name), expected, args.balanced)
    if args.show_first:
        print(json.dumps(first))
