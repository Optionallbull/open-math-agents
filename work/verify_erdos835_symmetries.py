#!/usr/bin/env python3
"""Screen prime-order symmetries of a (k+1)-coloring of J(2k,k)."""

from argparse import ArgumentParser
from math import comb, isqrt


def prime(q):
    return q > 1 and all(q % d for d in range(2, isqrt(q) + 1))


def fixed_sets(size, q, cycles, fixed_points):
    lo = max(0, (size - fixed_points + q - 1) // q)
    hi = min(cycles, size // q)
    return range(lo, hi + 1)


def allowed_color_actions(k, q, cycles):
    fixed_points = 2*k - q*cycles
    sizes = fixed_sets(k, q, cycles, fixed_points)
    fixed_vertices = sum(comb(cycles, j) * comb(fixed_points, k-q*j) for j in sizes)
    invariant_cliques = fixed_sets(k+1, q, cycles, fixed_points)
    if len(invariant_cliques) > 1:
        return []
    possible = invariant_cliques if invariant_cliques else range((k+1)//q + 1)
    adjacent_orbit = fixed_points > 0 or k % q != 0
    minimum_counts = []
    for used_cycles in range(cycles + 1):
        for used_points in range(fixed_points + 1):
            size = q*used_cycles + used_points
            if size >= k:
                continue
            available_cycles = cycles - used_cycles
            available_points = fixed_points - used_points
            remaining = k - size
            extensions = fixed_sets(remaining, q, available_cycles, available_points)
            fixed_extensions = sum(comb(available_cycles, j)
                                   * comb(available_points, remaining-q*j) for j in extensions)
            per_color = comb(2*k-size, k-1-size)
            assert per_color % remaining == 0
            minimum_counts.append((fixed_extensions, (per_color//remaining) % q))
    return [
        a for a in possible
        if (a != 0 or not adjacent_orbit)
        and ((fixed_vertices == 0) if k+1 == q*a
             else all(extensions >= (k+1 - q*a)*minimum
                      for extensions, minimum in minimum_counts))
    ]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="*", type=int, default=[16, 18, 22, 28, 30])
    args = parser.parse_args()
    for k in args.k:
        if k < 3:
            parser.error("k must be at least 3")
        primes = [q for q in range(2, 2*k + 1) if prime(q)]
        rows = [(q, c, allowed_color_actions(k, q, c))
                for q in primes for c in range(1, 2*k//q + 1)]
        survivors = [(q, c, action) for q, c, action in rows if action]
        print(f"k={k}: excluded {len(rows)-len(survivors)} of {len(rows)} prime-order cycle types")
        print("survivors (prime order, ground cycles, possible color cycles):", survivors)


if __name__ == "__main__":
    main()
