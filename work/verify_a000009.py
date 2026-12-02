"""Extend the finite clean-value window for the first conjecture of A000009."""

from bisect import bisect_right


LAST_INDEX = 100_000
INITIAL_BOUND = 379_172


def strict_partition_counts(limit):
    # Q(x) times Euler's product at x equals Euler's product at x^2.
    pentagonal = []
    rhs = [0] * (limit + 1)
    rhs[0] = 1
    k = 1
    while True:
        first = k * (3*k - 1) // 2
        if first > limit:
            break
        sign = 1 if k % 2 else -1
        for term in (first, first + k):
            if term <= limit:
                pentagonal.append((term, sign))
            if 2 * term <= limit:
                rhs[2 * term] = -sign
        k += 1
    counts = rhs
    for n in range(1, limit + 1):
        total = counts[n]
        for term, sign in pentagonal:
            if term > n:
                break
            total += sign * counts[n - term]
        counts[n] = total
    return counts


def find_chain(counts):
    minimum = bisect_right(counts, 17)
    chain = []
    index = bisect_right(counts, INITIAL_BOUND) - 1
    frontier = INITIAL_BOUND
    while 2 * frontier <= counts[-1]:
        for j in range(bisect_right(counts, 2 * frontier) - 1, index, -1):
            value = counts[j]
            last_possible_divisor = bisect_right(counts, value // 2)
            if all(value % counts[i] for i in range(minimum, last_possible_divisor)):
                if not frontier < value <= 2 * frontier:
                    raise RuntimeError(f"Invalid bridge: {frontier} to {value}")
                chain.append(j)
                index, frontier = j, value
                break
        else:
            raise RuntimeError(f"No clean successor of {frontier}")
    return chain


def main():
    counts = strict_partition_counts(LAST_INDEX)
    if any(a > b for a, b in zip(counts, counts[1:])):
        raise RuntimeError("Counts are not sorted")
    chain = find_chain(counts)
    print(f"{len(chain)} clean values found. First: q({chain[0]}) = {counts[chain[0]]}.")
    print(f"Last: q({chain[-1]}) = {counts[chain[-1]]}.")
    print(f"Sum of chain: {sum(counts[j] for j in chain)}.")


if __name__ == "__main__":
    main()
