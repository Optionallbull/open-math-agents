"""Verify the upper bound for all decimal lengths through a cutoff."""

import argparse
from bisect import bisect_right


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", type=int, nargs="?", default=10_000)
    args = parser.parse_args()
    if args.limit < 12:
        parser.error("the limit must be at least 12")

    tens = [1]
    for _ in range(args.limit + 1):
        tens.append(10 * tens[-1])
    target = [power - d**10 for d, power in enumerate(tens)]
    cap = 5 * tens[args.limit]
    scanned = 0
    exact_differences = 0
    x = 2
    while True:
        y = 5 if x == 2 else x + 1
        power = x**y
        if power >= cap:
            break
        digits = bisect_right(tens, power)
        while power < cap:
            while power >= tens[digits]:
                digits += 1
            scanned += 1
            for d in (digits - 1, digits):
                if not 12 <= d <= args.limit or power <= target[d]:
                    continue
                if power >= 5 * tens[d] or (x >= 4 and power * (x - 3) >= x * tens[d]):
                    continue
                exact_differences += 1
                difference = power - y**x
                if target[d] < difference < tens[d]:
                    raise SystemExit(f"Counterexample candidate: d={d} x={x} y={y}")
            y += 1
            power *= x
        x += 1
    print(f"Verified 12 <= d <= {args.limit} over {scanned} exponent pairs")
    print(f"Evaluated {exact_differences} differences after exact inequalities")
