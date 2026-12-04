"""Check five increasing proper-prime-factor orbits for a common term."""

import argparse
import heapq
from math import prod

from flint import fmpz


STARTS = (1, 393, 412, 668, 932)


def next_term(value: int) -> int:
    factors = fmpz(value).factor()
    if prod(p**exponent for p, exponent in factors) != value or not all(
        p.is_prime() for p, _ in factors
    ):
        raise ArithmeticError(f"Incomplete or uncertified factorization of {value}: {factors}")
    return value + 1 + sum(int(p) for p, _ in factors if p < value)


def verify(max_exponent: int) -> None:
    frontier = [(start, index) for index, start in enumerate(STARTS)]
    heapq.heapify(frontier)
    counts = [0] * len(STARTS)
    for exponent in range(30, max_exponent + 1):
        cutoff = 10**exponent
        while frontier[0][0] <= cutoff:
            value, index = heapq.heappop(frontier)
            if frontier[0][0] == value:
                other = frontier[0][1]
                raise ArithmeticError(f"Collision at {value}: {STARTS[index]} and {STARTS[other]}")
            counts[index] += 1
            heapq.heappush(frontier, (next_term(value), index))
        next_values = [value for value, _ in sorted(frontier, key=lambda item: item[1])]
        print(f"10^{exponent}: counts {counts}", flush=True)
        print(f"  first terms beyond the cutoff: {next_values}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("max_exponent", type=int)
    args = parser.parse_args()
    if args.max_exponent < 30:
        parser.error("the maximum exponent must be at least 30")
    verify(args.max_exponent)
