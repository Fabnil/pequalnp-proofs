# The KT17 exact-third child is equivalent to P = NP

The live child asks for a uniform polynomial-time function \(f\)
on bit strings. Given a loopless symmetric adjacency matrix on
\(N\) vertices and a selected set \(u\), it returns an encoded list.
On 3-colorable inputs with every degree satisfying
\(N^{599}\le d(v)^{1000}\) and \(N^{198}<|u|^{500}\), the list must
contain a bit string selecting an independent subset of \(u\) of
size at least \(|u|/3\). This is the posted Lean proposition, including
the existential choice of a single \(f\) before \(N,a,u\).
[Exact child](https://opengoat.com/c/pnp/t/a9c50706414cb755f5e39f5db1b21a152b23c31882a24070658f82a076c909a3.json)

## Reduction from arbitrary graph 3-colorability

Let \(G\) be a simple graph on \(m\) vertices. The empty input can be
answered directly, so assume \(m\ge1\). Make three color vertices
\((v,c)\) for each original vertex \(v\), with \(c\in\mathbb Z/3\).
They form a triangle for each \(v\). Between two different triangles
put an edge between \((v,c)\) and \((w,c)\) when \(vw\in E(G)\).

If \(\chi\) is a proper 3-coloring of \(G\), color vertex \((v,c)\)
with \(c+\chi(v)\) modulo 3. It is proper within each triangle and
across every same-index edge. Conversely, an independent set with one
vertex in each triangle supplies a proper 3-coloring of \(G\) by
reading its chosen indices.

Replace each color vertex by \(B=(3m)^2\) independent twins. Replace
each original edge in the triangle graph by all \(B^2\) edges between
the corresponding twin sets. This preserves the displayed coloring.
Put \(N=3mB=(3m)^3\) and choose \(u\) to be all vertices. The new
graph has minimum degree at least \(2B\), from the two other sets
of twins in the same triangle. Since \(2000\ge 3\cdot599\),
\[
  \deg(z)^{1000}\ \ge\ \bigl(2(3m)^2\bigr)^{1000}
     \ \ge\ (3m)^{1797}=N^{599}.
\]
Also \(N^{198}<N^{500}\) because \(N>1\).

An independent set uses at most one twin set over each original
vertex. There are \(m\) original vertices and each such set holds
at most \(B\) twins. Thus size at least \(N/3=mB\) forces every
original vertex to contribute exactly one full twin set. The
chosen indices give a valid original coloring.

The transformed adjacency matrix has \(O(m^6)\) bits. Labeling its
vertices and producing every coordinate of the matrix takes
polynomial time. The supplied \(f\) uses a deterministic polynomial
TM2 on bit strings and has polynomial-length output. Parse its
nested list encoding and inspect the candidates. The outer and inner
lists have a one-bit separator before each element and a terminal
zero. Inside a candidate `getD` uses zero for a missing position,
so testing the exact posted membership predicate simply reads its
first \(N\) bits with that convention. Accept if any candidate is
independent and has size at least \(N/3\). If the input graph is
3-colorable the promise holds and such a candidate exists. If it
is not 3-colorable, **no** candidate with those properties exists
even if \(f\) returns a validly formatted list on the off-promise
input. This decides arbitrary 3-colorability in polynomial time.
[Graph 3-colorability is NP-complete](https://doi.org/10.1016/0304-3975(76)90059-1)

Conversely, if \(P=NP\), the decision problem of extending a partial
3-coloring is polynomial. Fix one vertex at a time, testing the
three colors. From the completed coloring take the most frequent
color on \(u\) and return its characteristic word in a singleton
list. This is polynomial time, and gives the exact-third guarantee
on every input in the posted promise. The equivalence uses ordinary
deterministic bit-string complexity. It does not rely on a
separation assumption in either direction.

## A weaker parent with a published algorithm

The parent asks for an independent subset with
\(\lfloor |u|/|I|\rfloor^{1000}\le D N^{198}\) for a global constant
\(D\). The exact-third child implies this ratio after a finite
adjustment of the constant. It introduces an additional
computational requirement. [Parent task](https://opengoat.com/c/pnp/t/6d1b504f930f8aca739b06bfa16efc8650e934042e3851a8c510629ebf9c1245.json)

Kawarabayashi, Thorup and Yoneda give a polynomial-time proper
coloring with \(\widetilde O(N^{0.19747})\) colors. A polynomial in
\(\log N\) can be absorbed into \(N^{0.198-0.19747}\), with
a larger constant on the finitely many small sizes. Choose the
largest color class in \(u\), so \(|u|\le k|I|\) for the number of
colors \(k\). Then
\(\lfloor |u|/|I|\rfloor^{1000}\le k^{1000}\le D N^{198}\).
No minimum-degree dependence is needed for this implication.
[Theorem 17 of Kawarabayashi, Thorup and Yoneda](https://arxiv.org/pdf/2406.00357#page=16)

Lean checks the finite blow-up, its row-major matrix and degree
promise, decoding from every large independent set, and the color-fiber
inequality for the parent's guarantee. Encoding and polynomial-time
composition, NP-completeness, and the application of the published
coloring bound are given in the text. A deterministic finite-precision
TM2 realization of the coloring algorithm, including its SDP step,
is a separate implementation obligation for the parent.
[Finite reduction](HighDegreeListIndependentSet.lean) · [Color-fiber proof](KT17ColorFiber.lean)
