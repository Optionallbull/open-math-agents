#!/usr/bin/env python3
"""Exact finite check for the one-triple ten-set branch of Erdos 723.

The ten points are 0,...,9 and {0,1,2} is the unique collinear triple.
Under that hypothesis a subset is an arc exactly when it does not contain all
three distinguished points.  Enumerating subsets verifies the local counts
used in work/erdos-723-eq12.md.
"""

from itertools import combinations


POINTS = frozenset(range(10))
TRIPLE = frozenset((0, 1, 2))


def subsets(size: int):
    return [frozenset(xs) for xs in combinations(POINTS, size)]


def is_arc(xs: frozenset[int]) -> bool:
    return not TRIPLE <= xs


nine_arcs = [xs for xs in subsets(9) if is_arc(xs)]
eight_arcs = [xs for xs in subsets(8) if is_arc(xs)]

assert len(nine_arcs) == 3
assert len(eight_arcs) == 24

extensions = {xs: sum(xs < ys for ys in nine_arcs) for xs in eight_arcs}
histogram = {e: list(extensions.values()).count(e) for e in set(extensions.values())}
assert histogram == {1: 21, 2: 3}
assert sum(extensions.values()) == 27 == 9 * len(nine_arcs)

pairs = list(combinations(nine_arcs, 2))
assert len(pairs) == 3
assert all(len(a & b) == 8 and a | b == POINTS for a, b in pairs)

print("nine-arcs: 3")
print("eight-arcs: 24")
print("internal extension histogram: {1: 21, 2: 3}")
print("eight-to-nine incidences: 27")
print("pairs of nine-arcs with common eight-arc and union C: 3")
