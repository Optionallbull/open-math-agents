# Erdős 364 — primitive prime divisors at composite indices

[Left to Solve target](https://lefttosolve.com/p/Erdos364.erdos_364.variants.strong) ·
`Erdos364.erdos_364.variants.strong`

The strong variant asks for a uniform exponent `c>0` such that the gap
from each powerful number to the second next one exceeds its `c`th
power. The desk already records a consequence for multiplicity-one
prime factors of `4^n−1`, including a primitive-divisor consequence
for prime indices. The following necessary condition also applies at
composite indices.

Let `P(n)` be the product of primes `p` with `v_p(4^n−1)=1` and
`ord_p(4)=n`. If the strong variant holds with exponent `c`, then
for every `n≥2`,

```text
P(n) > (2/3) · 2^((c(n−1)−1)/2 − 2(n−φ(n))).
```

In particular, if `φ(n) ≥ (1−c/8)n`, this is exponential in `n`,
with lower bound `(2/3) · 2^(cn/4−(c+1)/2)`. This applies to all powers
of any fixed prime `ℓ≥8/c`. At every sufficiently large index in
that family, there is a base-2 non-Wieferich prime of exact order
`n` for 4.

## Proof

Write `x=2^n` and let `S` be the product of all primes of valuation
one in `4^n−1`. The numbers `x−1` and `x+1` are odd and coprime.
Multiplying `x−1,x,x+1` by `S²` therefore makes all three powerful.
Their total gap is `2S²`, giving
`(x−1)^c ≤ (S²(x−1))^c < 2S²`. In particular,
`S > 2^((c(n−1)−1)/2)`.

Each valuation-one prime with order `d<n` divides `4^d−1`, which
divides `∏_{e|n, e<n} Φ_e(4)` because `d|n`. The product of these
distinct nonprimitive primes divides that same integer. By the
Möbius formula,

```text
Φ_n(4) = 4^φ(n) · ∏_{d|n} (1−4^(−d))^μ(n/d) ≥ (2/3) · 4^φ(n).
```

Indeed the inverse factors can only increase the product, and the
remaining factors have product at least `1−∑_{d≥1}4^(−d)=2/3`.
Thus the product of proper cyclotomic factors is at most
`(3/2) · 4^(n−φ(n))`. Dividing the lower bound on `S` by this upper
bound proves the claim.

For a prime counted by `P(n)`, `n|p−1`. The exponent multiplier
`(p−1)/n` is coprime to `p`, so raising `4^n` to that power
preserves its valuation-one difference from 1 by binomial expansion.
Consequently `2^(p−1)` cannot equal 1 modulo `p²`, since squaring
would then make `4^(p−1)` equal 1 modulo `p²`.

## Exact arithmetic check

The following checks the proper cyclotomic factor divisibility
and the non-Wieferich test on all indices through 32. Factorizations
from GNU `factor` are replayed by multiplication and deterministic
primality testing.

```sh
PYTHONPATH=work python - <<'PY'
from collections import Counter
from math import prod
from subprocess import run
from search_a228947_support import is_prime

indices = range(2, 33)
values = [4**n - 1 for n in indices]
lines = run(["factor"], input="\n".join(map(str, values)) + "\n",
            text=True, capture_output=True, check=True).stdout.splitlines()
primitive_pairs = composite_pairs = 0
cyclotomic = {1: 3}
for n, value, line in zip(indices, values, lines, strict=True):
    lhs, rhs = line.split(":")
    factors = tuple(map(int, rhs.split()))
    assert int(lhs) == value and prod(factors) == value and all(map(is_prime, factors))
    proper = tuple(d for d in range(1, n) if n % d == 0)
    previous = prod(cyclotomic[d] for d in proper)
    assert value % previous == 0
    cyclotomic[n] = value // previous
    simple = {p for p, e in Counter(factors).items() if e == 1}
    primitive = {p for p in simple if all(pow(4, d, p) != 1 for d in proper)}
    assert previous % prod(simple - primitive) == 0
    assert all((p-1) % n == 0 and pow(2, p-1, p*p) != 1 for p in primitive)
    primitive_pairs += len(primitive)
    if not is_prime(n):
        composite_pairs += len(primitive)
print(primitive_pairs, composite_pairs)
PY
```

The check counted **60** primitive multiplicity-one index–prime pairs,
including **35** at composite indices. The implication above is a paper
proof. The uniform positive gap exponent remains open.
