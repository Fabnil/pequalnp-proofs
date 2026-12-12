# Exact cut statistics in succinct blocks

Let \(V\subseteq\{0,1\}^{n}\) be the vertex set of a directed graph.
A feasible cut is a Boolean labeling that is one on the starts, zero
on the forbidden vertices, and satisfies \(z(x)\le z(y)\) on every
edge \(x\to y\). All circuit sizes count full-binary gates.

A block presentation of \(V\) uses addresses \(i\in A\subseteq\{0,1\}^{m}\)
and at most \(s\) slots per address. Circuit wires on input \(i\) give
the present-slot bits and the \(n\)-bit vertex of each present slot.
The present slots over all addresses list every vertex exactly once.
A vertex decoder computes its address and slot on \(V\). Membership in
\(A\) need not have a circuit.

Split the edges into the internal edges and the crossing edges, using
the block addresses. Let \(r\) be the rational rank of the crossing
adjacency matrix on \(V\times V\), with a zero at every internal entry.
The full adjacency matrix can have arbitrary rank. Each vertex has a
specified signed integer feature vector of dimension \(D\).
An internal statistic may also count the pairs of each label type
against an additional specified kernel supported within blocks.

## The theorem

Suppose each address has a list of \(R\) candidate bit patterns of
length \(s\), given jointly by circuits and permitted to depend on the
address. Assume the list includes every locally feasible restriction
on present slots, allowing arbitrary values on absent slots.
Legality is tested on present slots against the internal edges and
the two pin predicates. Duplicate candidates are allowed.

Every feasible cut has a representative cut with exactly the same
\(D\) feature sums, the same specified internal statistics, and the
same four crossing edge counts for the four ordered label pairs.
The circuit size is polynomial in \(m+n,s,R,r,D\), the number and
bit lengths of the internal statistics, the feature bit lengths,
and the circuit description sizes of the presentation, candidates,
edge, pins and features. In particular the conclusion holds when
\(s=O(\log n)\), by listing all \(2^s\) masks. It also holds for
polynomial \(s\) if a succinct, fixed-width chain decomposition in
the reachability order is supplied for each block. No circuit for the
given cut is assumed.

For a quantitative version let \(D'\) count the unary features, the
\(2r\) crossing anchor features, and all the specified internal
statistics. Let \(B\) bound the signed bit length of their additive
per-block contributions for any one candidate. If all per-pair
contribution differences, legal-candidate bits, and candidate label
bits are supplied by one circuit of size \(G\), then using the cubic
weak learner gives gate count

\[
 C_{\mathrm{decode}}+G+
 O\big(R^2(m+1)(D'+1)^3(m+B+2)^4+R^2+Rs+s\log_2(s+1)\big).
\]

Here \(C_{\mathrm{decode}}\) is the gate count of the vertex decoder.
The base exact reconstruction theorem gives a polynomial bound without
using the improved weak learner.

## Crossing edges as unary constraints

If \(r>0\), choose an invertible \(r\times r\) submatrix \(C\) of the
crossing matrix, with row set \(I\) and column set \(J\). The identity

\[
 E_{\mathrm{cross}}(x,y)=E_{\mathrm{cross}}(x,J)C^{-1}
             E_{\mathrm{cross}}(I,y)
\]

gives \(r\) row features and \(r\) column features, each computed by
specializing one input of the crossing-edge circuit. Preserving the
true-label sums of these features preserves also their complementary
sums, since their totals on the fixed vertex set do not change.
The displayed factorization then preserves all four crossing label
counts. Rank zero gives the zero crossing matrix. The inverse is
used only in the proof and need not be evaluated by the cut circuit.
The scalar factorization is established in the finite Lean result
on pair statistics. [Finite pair-statistic proof](StructuredBooleanMeasurements.lean)

For the given cut the count of crossing pairs labeled \(1,0\) is
zero. Every candidate labeling preserving the anchor sums has the
same count, hence satisfies every crossing implication. This use of
the rank bound is unaffected by adding an arbitrary internal matrix.

## Block payoffs and legal choices

For a candidate \(a\), let \(p_j(i,a)\) be its contribution to the
\(j\)-th desired total in block \(i\). A unary statistic contributes
the sum over present slots labeled one. A specified internal
pair statistic contributes the sum over pairs of present slots of
the corresponding kernel entry when the candidate labels match.
These are computed within a single block by at most \(s\) or \(s^2\)
summands respectively. Their contribution bit length grows by
\(O(\log(s+1))\) beyond the input bit length. Include all the crossing
anchor features as unary statistics.

Choose the lexicographically least assignment \(f:A\to[R]\) among the
legal per-address candidate choices that realize these sums. This is
a well-defined choice from a finite nonempty set, because the given
cut has a candidate index at every address.

For \(a<b\), let

\[
 A_{a,b}=\{i\in A: f(i)\in\{a,b\},\
                    \text{both }a\text{ and }b\text{ are legal at }i\}.
\]

On \(A_{a,b}\), the bit \(\mathbf1[f(i)=b]\) is the lexicographically
least Boolean labeling with its profile for the features
\(p_j(i,b)-p_j(i,a)\). Indeed, reassigning \(a,b\) only on this
subset does not affect legality. Equality of the feature-difference
sums exactly preserves the global payoffs. A lexicographic improvement
on this subset, in the inherited address order, therefore improves
\(f\), which is impossible. The finite proof of this transfer works
for feature vectors in any additive commutative group.
[Lean feasibility and lexicographic transfer](BlockCutMoments.lean)

Compile each binary labeling by exact lexicographic reconstruction
on \(A_{a,b}\), with ordinary \(m\)-bit addresses. The theorem needs
no membership circuit for that subset. The compiled bit gives one
winner for the pair \(a,b\), with the reverse comparison opposite.
At every \(i\), the chosen candidate \(f(i)\) defeats every other
legal candidate, because \(i\) lies in each such comparison subset.
The unique legal candidate winning every comparison against another
legal candidate can therefore be found by \(O(R^2)\) gates.
A legal candidate is counted as winning automatically against an
illegal one. Empty comparison subsets use arbitrary fixed votes.
Return the selected candidate bit at the decoded present slot.
[Exact lexicographic reconstruction](CubicExactMomentSynthesis.md)

This proves the exact preservation claim. The binary comparators
share the contribution wires. There are at most \(\binom R2\)
pair compilers. A difference of \(B\)-bit signed contributions
requires at most \(B+1\) signed bits. Candidate selection and slot
routing have the additional costs shown in the statement.

## Width examples

If the reachability order in a block is partitioned into \(w\)
chains, with slot ranks in each chain supplied by the presentation,
any forward-closed restriction is a suffix on each chain. Listing
all threshold tuples yields \(R\le(s+1)^w\). Test the pins and all
internal edges on every tuple. A slot may have different chain
membership and rank at different addresses. A valid decomposition
requires that the listed chain order imply internal reachability.
We impose no bound on the incidence patterns between chains.

The graph on vertices \((i,t)\) with \(i\in\{0,1\}^{n-1}\) and
\(t\in\{0,1\}\), and edges \((i,0)\to(i,1)\), has adjacency rank
\(2^{n-1}\), as the submatrix from slot zero to slot one is the
identity. Here \(s=2\) and \(r=0\). If \(n\ge2\), add all edges
from slot one in addresses starting with zero to slot zero in
addresses starting with one. The graph remains a DAG, becomes
connected after ignoring edge directions, retains the identity
submatrix, and has crossing rank one. More generally, a disjoint
union of polynomial-length paths has width one inside each block
and admits the polynomial compilation via the path thresholds.

The graph description assumptions matter for iteration over the
slots. A succinct path of exponential length may have only one
chain, but its thresholds and the costs of computing their
feature contributions need not meet these bounds.
