"""Verify the Rowland-style record conjecture by skipping unit increments."""

import argparse
from bisect import bisect_right
from functools import cache
from math import gcd, isqrt, prod
from shutil import which
from subprocess import check_output

from sympy import factorint, isprime


DETERMINISTIC_LIMIT = 1 << 64
SYSTEM_FACTOR = which('factor')


@cache
def certified_prime(value):
    if not isprime(value):
        return False
    if value < DETERMINISTIC_LIMIT:
        return True

    # A Lucas certificate uses the full prime factorization of value - 1.
    # Every recursive primality check concerns a strictly smaller number.
    factors = exact_prime_factors(value - 1)
    for base in range(2, 10_000):
        if pow(base, value - 1, value) == 1 and all(
            pow(base, (value - 1) // prime, value) != 1 for prime in factors
        ):
            return True
    raise RuntimeError(f"No Lucas certificate found below base 10000 for {value}")


def exact_prime_factors(value):
    if value < 1:
        raise ValueError(f"Expected a positive value: {value}")
    if SYSTEM_FACTOR and value >= DETERMINISTIC_LIMIT:
        output = check_output([SYSTEM_FACTOR, str(value)], text=True)
        factors = {}
        for entry in output.split(':', 1)[1].split():
            prime = int(entry)
            factors[prime] = factors.get(prime, 0) + 1
    else:
        factors = factorint(value)
    if any(p < 2 or e < 1 for p, e in factors.items()):
        raise ValueError(f"Invalid factorization of {value}: {factors}")
    if prod(p**e for p, e in factors.items()) != value:
        raise ValueError(f"Incomplete factorization of {value}: {factors}")
    if any(not certified_prime(int(p)) for p in factors):
        raise ValueError(f"Uncertified factor in {value}: {factors}")
    return factors


def next_event(index, offset, limit):
    # A short direct scan often avoids factoring altogether.
    short_end = min(index + 64, limit)
    for step in range(index + 1, short_end + 1):
        odd = step % 2
        delta = gcd(step - 2 if odd else step, offset + 1 if odd else offset - 1)
        if delta > 1:
            return step, delta
    if short_end == limit:
        return limit + 1, 1

    next_step = None
    for adjusted_offset, odd in ((offset - 1, False), (offset + 1, True)):
        for prime in exact_prime_factors(adjusted_offset):
            step = 2 * prime
            residue = prime + 2 if odd else 0
            event = short_end + 1 + (residue - short_end - 1) % step
            if next_step is None or event < next_step:
                next_step = event
    argument = next_step - 2 if next_step % 2 else next_step
    divisor_offset = offset + 1 if next_step % 2 else offset - 1
    return next_step, gcd(argument, divisor_offset)


def scan(limit, report=True):
    # a(1)=2 and a(2)=4. The offset is even from step 2 onward.
    index, offset, count = 2, 2, 1
    records = [(2, 2)]
    event_indices = ([2], [])
    main_increments = []
    while index < limit:
        new_index, delta = next_event(index, offset, limit)
        if new_index > limit:
            break
        if delta <= 1:
            raise RuntimeError(f"Jump to a unit increment: {new_index}, {delta}")
        index = new_index
        offset += delta - 1
        count += 1
        event_indices[index % 2].append(index)
        if delta >= 661 and delta == index - 2 and 2 * delta <= limit:
            main_increments.append(delta)
        if delta > records[-1][1]:
            records.append((index, delta))
            twin = delta <= 5 or (certified_prime(delta) and certified_prime(delta - 2))
            if report:
                print(f"record n={index}, difference={delta}, passes={twin}", flush=True)
            if not twin:
                raise RuntimeError(f"Counterexample: difference {delta} at index {index}")
    return records, (index, offset, count), (event_indices, main_increments)


def verify_reduction_counts(data):
    event_indices, main_increments = data
    for r in main_increments:
        blocks = (r - 2) // (2 * isqrt(4 * r + 1))
        even_count, odd_count = (
            bisect_right(indices, 2 * r) - bisect_right(indices, r + 2)
            for indices in event_indices
        )
        split = 2 * blocks // 3
        if not (even_count < split and odd_count <= blocks - split):
            raise RuntimeError(f"R2 count fails at r={r}: {even_count}, {odd_count}, {blocks}")
    return len(main_increments)


def compare_direct(limit):
    a, record = 2, 1
    records = []
    for n in range(2, limit + 1):
        delta = gcd(n - 2 if n % 2 else n, a)
        a += delta
        if delta > record:
            records.append((n, delta))
            record = delta
    accelerated, (_, offset, _), _ = scan(limit, report=False)
    if accelerated != records or limit + offset != a:
        raise RuntimeError(f"Mismatched direct and event-by-event results at {limit}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=10**27)
    args = parser.parse_args()
    if args.limit < 2:
        parser.error("limit must be at least 2")
    compare_direct(min(100_000, args.limit))
    found, state, data = scan(args.limit)
    intervals = verify_reduction_counts(data)
    print(f"Last event, offset and event count: {state}")
    print(f"Verified {len(found)} records, of which {sum(d > 5 for _, d in found)} exceed 5.")
    print(f"a({args.limit}) = {args.limit + state[1]}")
    print(f"Both R2 count bounds pass on {intervals} complete canonical intervals.")
