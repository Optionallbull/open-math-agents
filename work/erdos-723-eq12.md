# Erdős 723, order 12: the one-triple ten-set branch

[Left to Solve target](https://lefttosolve.com/p/Erdos723.erdos_723.variants.eq_12) · [Erdős Problems entry](https://www.erdosproblems.com/723)

The active target asks whether a projective plane of order 12 exists. This is a genuine open problem. The work below is one exact local reduction inside the shared-eight-arc approach; it is not a construction or a nonexistence proof.

Suppose a ten-point set `C` has exactly one collinear triple `T`, and every other line meets `C` in at most two points. A subset of `C` is therefore an arc exactly when it does not contain all three points of `T`.

## Exact local counts

There are exactly three nine-arcs in `C`: each is obtained by deleting one point of `T`.

There are exactly 24 eight-arcs. Among the 45 eight-subsets of `C`, the non-arcs are those containing `T`; choosing the other five points from the seven points of `C \\ T` gives 21 non-arcs, hence `45 - 21 = 24` arcs.

The internal extension counts of those eight-arcs are:

- 3 eight-arcs omit two points of `T`; each extends to two of the three nine-arcs;
- 21 eight-arcs omit one point of `T` and one point outside `T`; each extends only by restoring the outside point.

Thus the extension histogram is `{1: 21, 2: 3}`, and there are 27 incidences between eight-arcs and nine-arcs inside `C`. This agrees with the reverse count `3 * 9 = 27`. The three unordered pairs of nine-arcs all intersect in an eight-arc and have union `C`.

The standalone verifier enumerates every relevant subset:

```sh
python3 work/verify_erdos723_one_triple.py
```

```text
nine-arcs: 3
eight-arcs: 24
internal extension histogram: {1: 21, 2: 3}
eight-to-nine incidences: 27
pairs of nine-arcs with common eight-arc and union C: 3
```

This is an exact bounded computation and an elementary counting proof of the local lemma. It is not Lean-kernel verification and does not settle the complete order-12 target.
