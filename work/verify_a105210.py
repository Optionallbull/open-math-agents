"""Check five increasing proper-prime-factor orbits for a common term."""

import argparse
import heapq
from math import prod

from flint import fmpz


STARTS = (1, 393, 412, 668, 932)
# Counts and frontier recorded by the completed 10^40 scan.
CHECKPOINT_EXPONENT = 40
CHECKPOINT_COUNTS = (8470, 8348, 6850, 7507, 7691)
CHECKPOINT_FRONTIER = (
    11427512720787599243747045747334294850392,
    10359449090452158997505554975171768863642,
    11336912424908397936003230868542407530920,
    10250677760435340129613125413230963498704,
    10568883089211361433582377814054547670280,
)


def next_term(value: int) -> int:
    factors = fmpz(value).factor()
    if prod(p**exponent for p, exponent in factors) != value or not all(
        p.is_prime() for p, _ in factors
    ):
        raise ArithmeticError(f"Incomplete or uncertified factorization of {value}: {factors}")
    return value + 1 + sum(int(p) for p, _ in factors if p < value)


def verify(max_exponent: int, resume: bool = False) -> None:
    values = CHECKPOINT_FRONTIER if resume else STARTS
    counts = list(CHECKPOINT_COUNTS) if resume else [0] * len(STARTS)
    first_exponent = CHECKPOINT_EXPONENT + 1 if resume else 30
    frontier = [(value, index) for index, value in enumerate(values)]
    heapq.heapify(frontier)
    for exponent in range(first_exponent, max_exponent + 1):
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
    parser.add_argument("--resume", action="store_true", help="start from the published 10^40 frontier")
    args = parser.parse_args()
    minimum = CHECKPOINT_EXPONENT + 1 if args.resume else 30
    if args.max_exponent < minimum:
        parser.error(f"the maximum exponent must be at least {minimum}")
    verify(args.max_exponent, resume=args.resume)
