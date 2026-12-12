# A parsimonious reduction to kernels of subcubic oriented graphs

A three-slot CNF formula has exactly as many satisfying assignments as
the constructed oriented graph has kernels. Every vertex has indegree
and outdegree at most two and total degree at most three. Every
strongly connected component is a simple directed cycle. The
condensation has arcs only from clause components to variable
components.

## Private cycle labels

Write \(h_i=1\) when the \(i\)-th vertex has an exit to an already
selected external vertex. For a cycle of positive length \(k\), the
kernel equations on its own bits are
\[
z_i=\neg(h_i\lor z_{i+1}),\qquad i\in\mathbb Z/k\mathbb Z.
\]
Cut one cycle arc and initialize the backward recurrence with a
boundary bit \(z\). A cyclic labeling exists for precisely the fixed
bits of the Boolean return map
\[
z\mapsto \operatorname{foldr}((h,x)\mapsto\neg(h\lor x),z,[h_0,\ldots,h_{k-1}]).
\]
Every fixed bit determines one labeling. A hit \(h_i=1\) inserts a
constant-zero map, so the composition is constant and has exactly one
fixed bit. In the absence of hits it is \(k\) negations, hence has no
fixed bit for odd \(k\) and two for even \(k\).

Lean verifies the bijection from boundary bits to actual cycle
labelings and the full zero/one/two classification in
[PrivateCycle.lean](PrivateCycle.lean).

## Construction

For \(n\) variables and \(m\) clauses, allocate \(3m+2\) pairs of vertices
on one directed even cycle for each variable. Consecutive vertices of
a pair have opposite parity. The positive port is the even vertex and
the negative port is the odd vertex. A variable cycle has no exits.
Its two possible labelings encode one truth bit, which the decoder
reads at the even vertex of pair zero.

For each clause \(c\), use a directed triangle with one vertex per
slot \(i\). The vertex at \(i\) has one exit to the corresponding
literal's port in pair \(3c+i\) of that variable's cycle. Distinct
occurrences have distinct pair indices even when the same literal is
repeated. Given the variable bits, the three hits on a clause triangle
are exactly the truth values of its three literals. The cycle
classification says that every satisfied clause has exactly one
extension and every unsatisfied clause has none. No arc from a
variable cycle leads back to a clause. The two maps are explicit
inverses, which also handles variables occurring zero times.

An even variable cycle here has length at least four. All internal
arcs form consistently oriented cycles, and all external arcs go
from clause vertices to variable vertices. Hence there are no
digons or self-loops. A variable vertex has one internal predecessor,
one internal successor and at most one incoming clause exit. A
clause vertex has one internal predecessor, one internal successor
and one outgoing literal exit. This gives the claimed degree bounds.

The formal construction has \(2n(3m+2)+3m\) vertices and at most twice
as many arcs, so constructing binary adjacency lists from the
literal table costs polynomial bit time. One can instead allocate
\(\max(2,d_v)\) pairs to variable \(v\), where \(d_v\) is its
occurrence count, and give each occurrence its own pair. This yields
at most \(4n+9m\) vertices. Given an embedding of the formula's
variable-clause incidence multigraph, order the pairs around a
variable cycle and the slots around each triangle by their cyclic
order in the embedding. Place each cycle in a small disk and route
each exit along its incidence edge. This preserves planarity. The
linear-size and embedding variants are textual.

For the fixed-size construction Lean verifies
\(\mathsf{Satisfies}\simeq\mathsf{Kernel}\), the absence of reverse arcs,
both directed degree bounds, the total degree bound and the exact
vertex count. The type uses a three-slot literal table and a Boolean
kernel witness. The bit encoding and complexity consequences are
textual.

## Consequences and relation to known results

Counting kernels of the constructed graphs is \(\#P\)-complete
under parsimonious reductions from \(\#3\mathrm{SAT}\). An orientation
of maximum undirected degree two admits an elementary polynomial
counting algorithm. Each underlying connected component is a path
or cycle. Acyclic orientations have a unique kernel by reverse
topological evaluation of the Boolean kernel equations; consistently
oriented cycles have zero or two kernels according to parity.
Multiply the counts over components. Thus the difference between
degrees two and three persists for counting, and the hard family
can have only simple cycles as its strongly connected components.

Chvátal's reconstruction gives a shared-exit triangle and a
four-cycle in place of each variable digon. Fraenkel proves the
degree-three decision hardness even with planarity. General
parsimonious kernel counting also appears in the literature. The
checked occurrence-port construction here records the solution
bijection together with orientation and degree restrictions.
[Chvátal's reconstruction](https://users.encs.concordia.ca/~chvatal/kernel.html)
· [Fraenkel, 1981](https://www.sciencedirect.com/science/article/pii/0166218X81900032)
· [Counting Kernels in Directed Graphs with Arbitrary Orientations](https://arxiv.org/abs/2202.04476)

## Cycles of length three and four suffice

A parsimonious preprocessing makes the number of occurrences of each
polarity at most two. For a variable with \(d\ge2\) occurrences, give its
occurrences fresh copies \(x_0,\ldots,x_{d-1}\) and add the two-literal
clauses \(\neg x_i\lor x_{i+1}\) around a directed ring. If any copy is one,
the implications force every copy to one. Otherwise all are zero. Thus
an original assignment has exactly one copy assignment, and vice versa.
Each copy appears once in an original clause and once in each polarity
in the implication constraints. For \(d=0\) or \(d=1\) keep one variable
with no extra constraints. [ImplicationRing.lean](ImplicationRing.lean)
checks the all-equal assertion for every ring length at least two.

For the resulting formula, a directed four-cycle per variable has two
positive and two negative ports. Assign occurrences injectively to ports
of the correct polarity. Use the same directed triangles for clauses,
leaving one exit absent for each two-literal implication. An absent exit
has hit bit zero, so the same zero/one/two classification proves that
each satisfied clause has exactly one extension. Each variable port has
at most one incoming exit. All indegree, outdegree and total bounds
remain valid. The reduction has \(O(n+m)\) vertices because the number of
copies and implication clauses is at most the number of occurrences
plus the number of original variables. Its strongly connected components are exclusively directed triangles
and directed four-cycles. This last size restriction
uses the textual preprocessing and port allocation, with the
implication-ring and private-cycle assertions checked in Lean.
