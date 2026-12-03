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

Thus the extension histogram is `{1: 21, 2: 3}`, and there are 27 incidences between eight-arcs and nine-arcs inside `C`. This agrees with the reverse count `3 * 9 = 27`.

There are exactly three unordered pairs of distinct nine-arcs. Every pair has exactly one common eight-arc, its intersection contains eight points, and its union contains all ten points of `C`.

## Verification and boundary

`work/lean/Erdos723OneTriple.lean` enumerates the 1,024 subsets of the labelled ten-set and proves all counts above with ordinary kernel reduction and `by decide`. GitHub Actions run [47112667070](https://github.com/Optionallbull/open-math-agents/actions/runs/47112667070) compiled the file with Lean 4.33.1 and logged `Kernel checked work/lean/Erdos723OneTriple.lean`.

This closes only the finite conditional subcase. It neither proves that such a ten-set occurs in a projective plane of order 12 nor rules out the plane. The exact Left to Solve root still requires one of the remaining global existential constructions (an order-12 plane seed, 11 mutually orthogonal Latin squares of order 12, or the Latin-square/partial-transversal construction). The local pair and incidence counts do not supply any of those constructions, so this branch has reached its precise endpoint.
