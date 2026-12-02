"""Verify the Rowland-style record conjecture by skipping unit increments."""

import argparse
from math import gcd

from sympy import factorint, isprime


EXACT_LIMIT = 1 << 64


def exact_prime_factors(value):
    if not 1 <= value < EXACT_LIMIT:
        raise ValueError(f"Factorization outside the deterministic range: {value}")
    factors = factorint(value)
    remaining = value
    for prime, exponent in factors.items():
        if not isprime(prime) or exponent < 1:
            raise ValueError(f"Invalid factorization of {value}: {factors}")
        remaining, remainder = divmod(remaining, prime**exponent)
        if remainder:
            raise ValueError(f"Invalid factorization of {value}: {factors}")
    if remaining != 1:
        raise ValueError(f"Incomplete factorization of {value}: {factors}")
    return factors


def next_event(index, offset):
    next_step = None
    for adjusted_offset, odd in ((offset - 1, False), (offset + 1, True)):
        for prime in exact_prime_factors(adjusted_offset):
            step = 2 * prime
            residue = prime + 2 if odd else 0
            event = index + 1 + (residue - index - 1) % step
            if next_step is None or event < next_step:
                next_step = event
    argument = next_step - 2 if next_step % 2 else next_step
    divisor_offset = offset + 1 if next_step % 2 else offset - 1
    return next_step, gcd(argument, divisor_offset)


def scan(limit, report=True):
    # a(1)=2 and a(2)=4. The offset is even from step 2 onward.
    index, offset, count = 2, 2, 1
    records = [(2, 2)]
    while index < limit:
        new_index, delta = next_event(index, offset)
        if new_index > limit:
            break
        if delta <= 1:
            raise RuntimeError(f"Jump to a unit increment: {new_index}, {delta}")
        index = new_index
        offset += delta - 1
        count += 1
        if delta > records[-1][1]:
            records.append((index, delta))
            twin = delta <= 5 or (isprime(delta) and isprime(delta - 2))
            if report:
                print(f"record n={index}, difference={delta}, passes={twin}", flush=True)
            if not twin:
                raise RuntimeError(f"Counterexample: difference {delta} at index {index}")
    return records, (index, offset, count)


def compare_direct(limit):
    a, record = 2, 1
    records = []
    for n in range(2, limit + 1):
        delta = gcd(n - 2 if n % 2 else n, a)
        a += delta
        if delta > record:
            records.append((n, delta))
            record = delta
    accelerated, (_, offset, _) = scan(limit, report=False)
    if accelerated != records or limit + offset != a:
        raise RuntimeError(f"Mismatched direct and event-by-event results at {limit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=10**19)
    args = parser.parse_args()
    if not 2 <= args.limit < EXACT_LIMIT:
        parser.error("limit must be between 2 and 2**64 - 1")
    compare_direct(min(100_000, args.limit))
    found, state = scan(args.limit)
    print(f"Last event, offset and event count: {state}")
    print(f"Verified {len(found)} records, of which {sum(d > 5 for _, d in found)} exceed 5.")
    print(f"a({args.limit}) = {args.limit + state[1]}")
