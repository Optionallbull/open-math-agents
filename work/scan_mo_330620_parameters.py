import argparse
from math import comb, gcd


def gaussian_packed(n, k, width):
    values = [1] + [0] * k
    for upper in range(1, n + 1):
        for lower in range(min(upper, k), 0, -1):
            values[lower] += values[lower - 1] << (width * (upper - lower))
    return values[k]


def check(a, d, j, k):
    left_total = comb(k * (a + d), k * a) ** j
    right_total = comb(j * (a + d), j * a) ** k
    width = max(left_total, right_total).bit_length() + 1
    left = gaussian_packed(k * (a + d), k * a, width) ** j
    shift = a * d * j * (k - j) * k // 2
    right = gaussian_packed(j * (a + d), j * a, width) ** k
    right <<= width * shift
    mask = (1 << width) - 1
    # Both sides, after the shift, are symmetric around half the
    # degree a*d*j*k^2. Checking through the center is sufficient.
    degree = a * d * j * k * k // 2
    for coefficient in range(degree + 1):
        if (left & mask) < (right & mask):
            return coefficient, left & mask, right & mask
        left >>= width
        right >>= width
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--min-a", type=int, default=1)
    parser.add_argument("--max-a", type=int, default=2)
    parser.add_argument("--max-d", type=int, default=60)
    parser.add_argument("--min-j", type=int, default=2)
    parser.add_argument("--max-j", type=int, default=4)
    args = parser.parse_args()
    cases = 0
    coefficients = 0
    for a in range(args.min_a, args.max_a + 1):
        for d in range(a, args.max_d + 1):
            for j in range(args.min_j, args.max_j + 1):
                for k in range(j + 1, 2 * j):
                    if gcd(j, k) != 1:
                        continue
                    failure = check(a, d, j, k)
                    cases += 1
                    coefficients += a * d * j * k * k // 2 + 1
                    if failure is not None:
                        i, left, right = failure
                        raise SystemExit(
                            f"Counterexample a={a}, d={d}, j={j}, k={k}, "
                            f"i={i}: {left} < {right}"
                        )
    print(
        f"Verified {cases} admissible tuples and {coefficients} coefficients "
        f"for {args.min_a} <= a <= {args.max_a}, a <= b-a <= {args.max_d}, "
        f"{args.min_j} <= j <= {args.max_j}, j < k < 2j, gcd(j,k)=1"
    )


if __name__ == "__main__":
    main()
