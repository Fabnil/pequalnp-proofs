# Decoding a rigidity witness into a clique

Use the binary output of the [monotone clique projection](monotone-clique-projection.md). Fix the field \(F=\mathbb F_q\), the target rank \(r\), the graph \(G\), and the clique target \(k\). Let \(C\) be the projected matrix of order \(N\), and let \(D\) be the admissible Desk threshold used by the projection.

**Theorem.** Given a field matrix \(Y\) of rank at most \(r\) at Hamming distance at most \(D\) from \(C\), the decoder below produces a \(k\)-clique of \(G\) in deterministic polynomial time in the explicit instance size. For fixed \(q,r\) it uses deterministic logspace. A clique yields a near-rigidity witness in the other direction by extending the indicator rectangle of its selected groups. The same decoder works if the distance bound is increased by any integer \(\eta\) with \(0\le\eta<h^2/4\), where \(h\) is the Walsh order used for the graph projection.

## Removing the calibrator and the extra rank

Write \(A\) for the binary matrix produced by the mirror-anchor gadget of the projection, \(m\) for its side, and \(d\) for the rank-one target budget. In the next construction step, \(B_0\) consists of \(A\), balanced strips and the first all-ones anchor of width \(L\). The full core is \(B_*=\operatorname{diag}(B_0,J_L^{\oplus(r-1)})\). The final output is \(C=\operatorname{diag}(B_*,P)\) with a pad of weight \(D-mL-d\). Its pad-gain and pivot estimates are those in the exact higher-rank proof. [Exact-gap construction](exact-rigidity-padding.md)

Let \(E_*\) count the errors of \(Y\) on \(B_*\) and let \(E_P\) count its errors on the two core–pad cross strips. Let \(G_P\) be its gain relative to zero on the pad. Subtracting the pad weight from the assumed total budget gives
\[
 E_*+E_P\le mL+d+\eta+G_P.
\]
By construction, \(d+\eta\le m^2\): the mirror projection has \(d\le10m_0^2\) and \(\eta<h^2/4\le m_0^2/4\) for \(m=9m_0\). By the exact-lift pad bound, \(G_P\le L^2/8\), so the errors among the \(r\) anchors are at most \(mL+m^2+L^2/8<L^2/4\). The cross-error argument of the exact-lift proof applies to this witness because it only uses this bound on anchor errors and the rank constraint. Each active pad row or column must hit a sampled anchor pivot on each good sample. The cross cost therefore satisfies \(E_P\ge G_P\). In particular
\[
 E_*\le mL+d+\eta<L^2.
\]

For the \(r-1\) pure anchors of \(B_*\), sample one representative row and one representative column in each anchor independently and uniformly. Write \(E_A\) for the number of errors among these pure anchors, \(E_X\) for the number of cross errors to \(B_0\), and \(Z\) for the sum of cross support products bounding the cost of the Schur correction. The proof of the exact-gap lift gives \(\mathbb E Z\le E_X^2/(4L^2)\). The expected number of erroneous pivot entries is exactly \(E_A/L^2\). Define the choice cost to be the number of erroneous pivot entries plus \(Z/(E_X+1)\). Its expectation is at most \((E_A+E_X/4)/L^2<1\).

Conditional expectation deterministically finds a choice of cost below one. Every summand depends on at most one row index and one column index, so its conditional expectation can be evaluated by summing a table of at most \(L^2\) entries with the indices already chosen held fixed. Choose each successive index with a conditional expectation no greater than the preceding average. The final pivot is an identity and \(Z\le E_X\). Taking the Schur complement thus gives a rank-at-most-one competitor on \(B_0\) of cost at most \(E_*\). For \(r=1\) there are no pure pivots and the competitor is already on \(B_0\).

## Rounding the rectangle and recovering a clique

Round the rank-one competitor to its support rectangle. Its signed score on \(B_0\) is at least \(L^2+\operatorname{wt}(A)-d-\eta\ge L^2-m^2>4m^2\). The balanced-anchor argument therefore adds all first-anchor rows and columns with nondecreasing score. Restricting to \(A\) gives a rectangle of score at least \(\operatorname{wt}(A)-d-\eta\).

In the mirror gadget, this last lower bound equals the full mirror-anchor score plus \((k-\tfrac12)h^2-\eta\). It is at least the full mirror-anchor score because \(k\ge1\) and \(\eta<h^2/4\). The mirror-anchor argument therefore adds the full anchor without decreasing score. Its restriction to the graph matrix \(B\) scores at least \((k-\tfrac12)h^2-\eta\). The same rectangle of the ideal matrix \(W\otimes J_h\) has score strictly greater than \((k-1)h^2\), since the Walsh discrepancy for any rectangle is less than \(h^2/4\).

Normalize each selected group size by \(h\). Round row fractions to zero or one to maximize the ideal bilinear score for the fixed column fractions. Then round the column fractions for those integer row choices. Each stage is a coordinate-wise linear optimization and weakly increases the score. The resulting rectangle of \(W\) has integral score at least \(k\). The intersection vertices with no nonneighbor in that intersection form a clique of size at least \(k\) by the [ideal rectangle lemma](SignedCliqueRectangle.lean).

Conversely, a supplied \(k\)-clique gives a rectangle using its full Walsh groups, whose score is sufficient by the same discrepancy bound. Include the full mirror anchor and the full balanced first anchor, adjoin the \(r-1\) pure anchor factors, and predict zero on the pad and its cross strips. This gives a field matrix of rank at most \(r\) with cost at most \(D\).

## Space bound

When \(r,q\) are fixed, enumerate all representative choices for the \(r-1\) pure anchors instead of using conditional expectation. The number of stored addresses is constant. Check the pivot errors and support-product cost using integer counters, scanning the read-only witness as needed. An acceptable sample exists by the strict expectation bound. Any Schur-complement entry can be recomputed from the retained sample addresses and the read-only witness.

The low distance bound on \(B_0\) excludes the zero competitor, because its first anchor alone has \(L^2\) ones. Find a nonzero Schur-complement entry by scanning. For a rank-one matrix, its support rows are exactly the nonzero positions of that pivot column, and its support columns are exactly the nonzero positions of its pivot row. Thus the graph rectangle's selected rows and columns can be queried as needed, without storing the rectangle. Each Walsh group count and each score used in the two rounding stages can be recomputed by a constant number of nested scans with logarithmic counters. A final scan emits the vertices satisfying the intersection and adjacency test. A witness supplied in field factors also supports recomputing entries on demand. All the field values have constant bit size at fixed \(q\).

The signed clique threshold and the Schur rank inequality are Lean-checked in their respective finite lemmas. The decoding procedure and its complexity bounds are given by the written argument.
