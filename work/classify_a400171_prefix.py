#!/usr/bin/env python3
"""Exact prefix sieve for hypothetical equality cases in OEIS A400171.

For each prime p, an exponent e satisfies 0 <= e < p.  If e = 1 then
p must not divide the primorial logarithm; if e >= 2 then p must divide it.
The residue only depends on exponents at primes at most p.
"""

from collections import Counter


PRIMES = (2, 3, 5, 7, 11, 13, 17)


def extend(profiles, prime, weight):
    extended = []
    repeated = []
    for profile in profiles:
        prefix = sum(exponent * w for exponent, w in zip(profile, weights[: len(profile)]))
        extended.append(profile + (0,))
        if (prefix + weight) % prime != 0:
            extended.append(profile + (1,))
        for exponent in range(2, prime):
            if (prefix + exponent * weight) % prime == 0:
                item = profile + (exponent,)
                extended.append(item)
                repeated.append(item)
    return extended, repeated


weights = []
weight = 1
profiles = [()]
results = []
for prime in PRIMES:
    weights.append(weight)
    profiles, repeated = extend(profiles, prime, weight)
    results.append((prime, weight, len(profiles), repeated))
    weight *= prime


assert [len(row[3]) for row in results] == [0, 0, 2, 6, 17, 50, 149]
assert len(profiles) == 469

for prime, weight, count, repeated in results:
    distribution = Counter(profile[-1] for profile in repeated)
    print(
        f"p={prime:2d} weight={weight:6d} "
        f"valid_prefixes={count:3d} repeated={len(repeated):3d} "
        f"distribution={dict(sorted(distribution.items()))}"
    )
