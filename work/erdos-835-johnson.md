# Erdős 835 — prime-order symmetry restrictions

[Left to Solve target](https://lefttosolve.com/p/Erdos835.erdos_835.variants.johnson) ·
\(\texttt{Erdos835.erdos\_835.variants.johnson}\)

Suppose the \(k\)-subsets of \(2k\) points admit a proper Johnson-graph
coloring with \(k+1\) colors, and a permutation \(\sigma\) of prime
order \(q\) on the points preserves the coloring up to relabeling.
Let \(\sigma\) have \(c\) cycles of length \(q\) and \(f=2k-qc\)
fixed points. The following tests restrict \(c\) and the number \(a\)
of \(q\)-cycles in the induced permutation of the colors.

1. A \(\sigma\)-invariant \((k+1)\)-set with \(j\) full \(q\)-cycles
   gives a clique whose \(k\)-subsets are identified with its points
   by taking the missing point. Every color occurs once. Hence
   \(a=j\), and two invariant cliques with different \(j\) give
   a contradiction.
2. If \(f>0\) or \(q\nmid k\), there exists a \(k\)-set made up of
   some full cycles, some fixed points, and one proper nonempty
   consecutive segment of one cycle. It and its translate are
   adjacent, so \(a\ne0\). For \(f>0\) this construction is possible
   because the intervals \([jq+1,jq+q-1+f]\), \(0\le j<c\),
   cover all sizes from 1 through \(2k-1\). For \(f=0,\ q\nmid k\),
   use the quotient and remainder of \(k\) by \(q\).
3. For each color, its blocks form a Steiner system: every
   \((k-1)\)-subset lies in exactly one block of that color, since
   its \(k\)-supersets form a clique of size \(k+1\). Thus for any
   fixed set \(U\) of size \(j<k\), the number of that color's blocks
   containing \(U\) is \(\lambda_j=\binom{2k-j}{k-1-j}/(k-j)\).
   If \(U\) is invariant and the color is fixed, \(\sigma\) acts
   on these blocks. At least \(\lambda_j\bmod q\) of them are fixed.
   The total number of invariant \(k\)-supersets of \(U\), counted
   by choosing cycles and fixed points outside \(U\), must be at
   least \((k+1-qa)(\lambda_j\bmod q)\). If the color permutation
   has no fixed color, there cannot be any invariant \(k\)-set.

The tests extend the large-prime symmetry exclusion already reported
for \(k=16\) on the Erdős problem page. Exact arithmetic in
[verify_erdos835_symmetries.py](verify_erdos835_symmetries.py) gives:

| \(k\) | Prime-order point cycle types excluded | Tested |
|---:|---:|---:|
| 16 | 39 | 45 |
| 18 | 43 | 53 |
| 22 | 58 | 67 |
| 28 | 78 | 88 |
| 30 | 85 | 96 |

At \(k=16\) the surviving pairs \((q,c)\) are
\((2,15),(2,16),(3,10),(5,6),(7,4),(17,1)\).
These tests give necessary conditions on equivariant colorings.
They leave other symmetries and colorings with no nontrivial symmetry
unresolved. The unrestricted Lean target remains open.
