# Erdős 151 — a five-color condition on triangle edges

[Left to Solve brief](https://lefttosolve.com/p/Erdos151.erdos_151.variants.cliqueFree_four) · [Lean construction](lean/Erdos151.lean)

Let \(G\) be a \(K_4\)-free graph on \(n\) vertices. Let \(T\) be the spanning subgraph consisting of the edges of \(G\) in at least one triangle. If \(T\) is 5-colorable, then \(\tau(G)\le n-H(n)\). The condition is on \(T\), so \(G\) itself can require more than five colors.

Give each vertex its proper color in \(T\), numbered cyclically from 0 to 4. Include every edge outside \(T\) in a spanning subgraph \(F\). Include an edge of \(T\) when its endpoints have adjacent colors on the five-cycle. A triangle of \(G\) has three distinct colors. These three colors can neither be pairwise adjacent on the cycle nor pairwise nonadjacent, since the complement is another five-cycle. Thus \(F\) is triangle-free and contains an edge from each triangle of \(G\). It also contains the edges in no triangle.

Every maximal clique of size at least two in a \(K_4\)-free graph is a triangle or an edge in no triangle. Hence an independent set in \(F\) contains no maximal clique of size at least two in \(G\). By the definition of \(H(n)\), there is such an independent set of size at least \(H(n)\). Its complement is the desired transversal. Any counterexample therefore has triangle-edge subgraph of chromatic number at least six.

## Iterative deletion extension

Repeatedly remove an edge in exactly one remaining triangle, or an edge in no remaining triangle. If the triangle-edge subgraph of the final graph is 5-colorable, the same bound applies to \(G\). There is a red-blue coloring of the final graph in which every triangle sees both colors, using the two complementary five-cycles. Reinsert the removed edges in reverse order. An edge reappears in at most one triangle with both other edges already present. If those two edges have the same color, give the edge the other color. Otherwise either choice works. Finally give every original edge in no triangle the color red. The red edges form the required spanning subgraph. In particular a minimum obstruction to this route has a nonempty subgraph whose edges each lie in at least two triangles and whose chromatic number is at least six.

Lean checks the construction of \(F\) from the proper coloring of the triangle edges, including the exact five-color check. The clique-transversal implication and the iterative deletion extension are ordinary proofs above. The unrestricted \(K_4\)-free target remains open. The general triangle-free hitting-subgraph method is discussed in [this prior work](https://erdosproblemaday.com/day/151-reasoning-run-and-the-n39-claim).
