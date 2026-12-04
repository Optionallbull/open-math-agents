#!/usr/bin/env python3
"""Exact fixed-support search with unreduced integer products and root intervals."""

from argparse import ArgumentParser
from collections import Counter
from math import isqrt
from time import perf_counter

from search_a228947_support import is_prime, support_possible


def solve(factor_count, first_prime=None, progress=False, filter_depth=None,
          prime_min=None, prime_max=None):
    counters, solutions = Counter(), []
    support_cache = {}
    started = perf_counter()
    last_report = started

    def visit(rows, lower_num, lower_den, upper_num, upper_den, phi_num, phi_den):
        nonlocal last_report
        counters["visit"] += 1
        if progress and counters["visit"] % 1_048_576 == 0:
            now = perf_counter()
            if now - last_report > 8:
                last_report = now
                print(f"{factor_count} progress {dict(counters)} {rows} {now - started:.3f}s",
                      flush=True)

        remaining = factor_count - len(rows)
        target_num = phi_den + phi_num
        lower_cmp = lower_num * phi_den - lower_den * target_num
        if lower_cmp > 0 or (remaining and lower_cmp == 0):
            counters["prune_positive"] += 1
            return
        upper_gap = upper_den * target_num - upper_num * phi_den
        if not remaining:
            if lower_cmp == 0:
                solutions.append(tuple((base, exponent) for base, exponent, _, _ in rows))
                return
            if upper_gap >= 0:
                counters["prune_negative"] += 1
                return

        if remaining and upper_gap > 0:
            counters["prime_nodes"] += 1
            first = rows[-1][0] + 2 if rows else 3
            if remaining == 1:
                # Solve A p² - B p + C <= 0 for the last possible p.
                b = upper_den * (phi_den + 2 * phi_num)
                c = upper_den * phi_num
                high = (b + isqrt(b * b - 4 * upper_gap * c)) // (2 * upper_gap)
            else:
                def possible(p):
                    x, y = p**remaining, (p - 1)**remaining
                    return upper_num * phi_den * x * x >= (
                        upper_den * y * (phi_den * x + phi_num * y)
                    )

                if not possible(first):
                    counters["prime_block_empty"] += 1
                    return
                low_ok, high_fail = first, 2 * first
                while possible(high_fail):
                    low_ok, high_fail = high_fail, 2 * high_fail
                while low_ok + 1 < high_fail:
                    middle = (low_ok + high_fail) // 2
                    if possible(middle):
                        low_ok = middle
                    else:
                        high_fail = middle
                high = low_ok

            if high < first:
                counters["prime_block_empty"] += 1
                return
            # Solve A p² - B p - C >= 0 (strict if another prime follows).
            c = lower_num * phi_den
            b = c + lower_den * phi_num
            a = -lower_cmp
            root_floor = (b + isqrt(b * b + 4 * a * c)) // (2 * a)
            at_floor = a * root_floor * root_floor - b * root_floor - c
            advance = at_floor <= 0 if remaining > 1 else at_floor < 0
            low = max(first, root_floor + advance)
            if low > high:
                counters["prime_block_empty"] += 1
                return
            counters["prime_maximum_hi"] = max(counters["prime_maximum_hi"], high)
            if remaining != 1 or high - low <= 40 or all(row[3] for row in rows):
                for prime in range(low | 1, high + 1, 2):
                    if not is_prime(prime):
                        continue
                    if filter_depth == len(rows) + 1 and not (
                        prime_min <= prime <= prime_max
                    ):
                        continue
                    if remaining == 1:
                        support = tuple(row[0] for row in rows) + (prime,)
                        possible_support = support_cache.get(support)
                        if possible_support is None:
                            possible_support = support_possible(support)
                            if len(support_cache) < 200_000:
                                support_cache[support] = possible_support
                        if not possible_support:
                            counters["support_impossible"] += 1
                            continue
                        counters["complete_support"] += 1
                    else:
                        counters["prefix_extensions"] += 1
                    power = prime * prime
                    visit(
                        rows + ((prime, 2, power, False),),
                        lower_num * (prime * power - 1), lower_den * (prime - 1) * power,
                        upper_num * prime, upper_den * (prime - 1),
                        phi_num * (prime - 1), phi_den * prime,
                    )
                return
            counters["split_for_prime"] += 1

        _, index = min(
            (base * power, index)
            for index, (base, _, power, fixed) in enumerate(rows)
            if not fixed
        )
        prime, exponent, power, _ = rows[index]
        counters["exponent_nodes"] += 1
        counters["exponent_maximum"] = max(counters["exponent_maximum"], exponent)
        prefix, suffix = rows[:index], rows[index + 1:]
        local_numerator = prime * power - 1
        visit(
            prefix + ((prime, exponent, power, True),) + suffix,
            lower_num, lower_den,
            (upper_num // prime) * local_numerator, upper_den * power,
            phi_num, phi_den,
        )
        prime_square = prime * prime
        new_power = power * prime_square
        visit(
            prefix + ((prime, exponent + 2, new_power, False),) + suffix,
            (lower_num // local_numerator) * (prime * new_power - 1),
            lower_den * prime_square, upper_num, upper_den, phi_num, phi_den,
        )

    if first_prime is None:
        visit((), 1, 1, 1, 1, 1, 1)
    else:
        p, power = first_prime, first_prime**2
        visit(((p, 2, power, False),), p * power - 1, (p - 1) * power,
              p, p - 1, p - 1, p)
    return solutions, counters


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("factor_count", type=int)
    parser.add_argument("--first-prime", type=int)
    parser.add_argument("--progress", action="store_true")
    parser.add_argument("--filter-depth", type=int)
    parser.add_argument("--prime-min", type=int)
    parser.add_argument("--prime-max", type=int)
    args = parser.parse_args()
    if args.factor_count < 2:
        parser.error("factor_count must be at least 2")
    if args.first_prime is not None and (
        args.first_prime < 3 or not is_prime(args.first_prime)
    ):
        parser.error("--first-prime must be an odd prime")
    if args.filter_depth is not None and (
        args.prime_min is None or args.prime_max is None
        or args.prime_min > args.prime_max
    ):
        parser.error("a filter depth requires an ordered prime interval")
    started = perf_counter()
    answer, counters = solve(
        args.factor_count, args.first_prime, args.progress,
        args.filter_depth, args.prime_min, args.prime_max,
    )
    print(args.factor_count, args.first_prime, len(answer), answer, dict(counters),
          f"{perf_counter() - started:.3f}s", flush=True)


if __name__ == "__main__":
    main()
