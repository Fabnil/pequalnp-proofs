# A monotone projection from clique to exact rigidity membership

Write \(R_{r,F}(A)\) for the minimum entrywise Hamming distance to a matrix of rank at most \(r\) over \(F\). A monotone projection replaces every output coordinate by a constant or one unnegated input bit. Such a substitution adds no Boolean gates and preserves the number of NOT gates.

**Theorem.** Fix a finite field \(F=\mathbb F_q\), integers \(v,r\ge1\), and a clique target \(1\le k\le v\). There is a deterministic monotone projection \(G\mapsto C(G)\) from the adjacency bits of an undirected simple graph on \(v\) vertices to a binary matrix of power-of-two order \(N=O(rv^5+q^r r^4)\). There is a fixed \(t=\lceil(r+1)/2\rceil\), independent of \(G\), with \(r+1\le N\) and \(2r4^t\le N\). At the [Desk threshold](https://opengoat.com/c/pnp/t/0f52e4f576e730122392435816a8b3a2da17b7a65b8e7237ec3dcb8c0d56003c.json),
\[
 D_{r,t}(N)=\min\left\{\left\lfloor\frac{N(N-r)}4\right\rfloor,
 \left\lfloor\frac{Nt(N-r)}{2(r+1)}\right\rfloor\right\},
\]
one has
\[
 R_{r,F}(C(G))\le D_{r,t}(N)\iff \omega(G)\ge k,
 \qquad R_{r,F}(C(G))>D_{r,t}(N)\iff \omega(G)<k.
\]
The order and the locations of copied bits depend only on \(v,k,r,q\). For fixed \(q,r\), \(N=\Theta(v^5)\) and every output has rigidity distance \(\Omega(N^{8/5})\) from the threshold, on its respective side. The field-independent variant of exact rank padding gives a common binary output over all fields at order \(O(rv^5+(r+1)^{O(r)})\).

## Ideal signed rectangles

For a real matrix \(W\), let \(\sigma(W)\) be its maximum sum on a rectangle of rows and columns, allowing empty rectangles. Use the ideal matrix
\[
 W_{ij}=
 \begin{cases}
 1 & i=j,\\
 0 & \{i,j\}\in E(G),\\
 -1 & i\ne j\text{ and }\{i,j\}\notin E(G).
 \end{cases}
\]
For row set \(S\) and column set \(T\), put \(I=S\cap T\). A row in \(S\setminus I\) contributes at most zero. A row \(i\in I\) that has a nonneighbor \(j\in I\setminus\{i\}\) also contributes at most zero, since its diagonal \(+1\) is canceled by the \(-1\) at \(j\). The remaining rows form a clique \(K\subseteq I\) and contribute at most one each. So the rectangle sum is at most \(|K|\le\omega(G)\). Taking \(S=T\) equal to a maximum clique attains \(\omega(G)\). In particular \(\sigma(W)=\omega(G)\).

## Binary realization with a fixed offset

Let \(h\) be the least power of two strictly exceeding \(16v^4\), and let \(H_h\) be the signed Walsh matrix of order \(h\). Set \(m_0=vh\). Form a binary matrix \(B\) of order \(m_0\) by replacing every \(+1\) block in \(W\) by all ones, every \(-1\) block by all zeros, and every \(0\) block by the binary version of \(H_h\). Equivalently, diagonal blocks are all ones, and every off-diagonal block copies its undirected edge bit into the positive Walsh slots and sets the other slots to zero. This is a monotone projection.

For an arbitrary rectangle in \(B\), the score in its signed matrix \(2B-\mathbf1\) differs from the score in \(W\otimes J_h\) by at most \(v^2h^{3/2}<h^2/4\). Indeed a rectangle in each Walsh block has absolute signed sum at most \(h^{3/2}\) by orthogonality and Cauchy–Schwarz. The maximum over rectangles in \(W\otimes J_h\) is exactly \(h^2\sigma(W)\). The normalized selected row and column counts in each group lie in \([0,1]\); the bilinear score is an average of Boolean rectangle scores by independent rounding, and using whole groups attains the maximum. Therefore
\[
 \big|\sigma(2B-\mathbf1)-h^2\omega(G)\big|<h^2/4. \tag{1}
\]
The Walsh rectangle estimate is also used by Dan et al. in their arbitrary-budget rank-one hardness reduction. Here the next anchor makes the variable Hamming contribution cancel without negating the input bits. [Dan et al., Lemma 9 and Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.41/LIPIcs.MFCS.2018.41.pdf)

Partition the entries of \(B\) into its \(vh^2\) fixed diagonal ones, a set of \(u\) variable slots, and the fixed zeros. Let \(s\) be the number of ones in those \(u\) slots. Use a new anchor of side \(a=8m_0\), initially all ones. At the corresponding coordinates in its upper-left \(m_0\)-square corner, place a second copy of every variable slot, retaining the same variable. The resulting anchor \(E\) has \(u-s\) zeros, and each anchor row and column has at most \(m_0\) zeros. Complete \(A\) as the matrix of order \(m=m_0+a=9m_0\) with diagonal blocks \(B,E\). For its two borders use the binary versions of \(\mathbf1_{m_0}z^\mathsf T\) and \(z\mathbf1_{m_0}^\mathsf T\), where \(z\) has length \(a\) and equal numbers of positive and negative signs.

Every optimal signed rectangle in \(A\) contains the full anchor. If it selects at most \(3m_0\) anchor rows and at most \(3m_0\) anchor columns, it has at most \(16m_0^2\) entries. The full anchor alone scores at least \(a^2-2m_0^2=62m_0^2\). Otherwise, suppose it selects more than \(3m_0\) anchor rows. Each missing anchor column gains at least the number of selected anchor rows minus \(2m_0\) on the anchor and loses at most \(m_0\) on the data rows. Its marginal gain is strictly positive. Once every anchor column is selected, each missing anchor row is profitable by the same estimate. Starting with more than \(3m_0\) selected anchor columns gives the transposed argument. With the anchor full, the balanced borders contribute zero for every choice of data rows and columns. Consequently
\[
 \begin{aligned}
 \sigma(2A-\mathbf1)&=a^2-2(u-s)+\sigma(2B-\mathbf1),\\
 \operatorname{wt}(A)&=vh^2+s+a^2-(u-s)+m_0a.
 \end{aligned}
\]
For a binary target, rank-one Hamming approximation is attained by an indicator rectangle over any field. Replacing nonzero outer-product coordinates by ones preserves support and weakly improves agreement. Subtracting the signed optimum from the weight gives
\[
 R_{1,F}(A)=\kappa-\sigma(2B-\mathbf1),\qquad
 \kappa=vh^2+u+m_0a. \tag{2}
\]
Thus \(s\) cancels exactly. Each input graph bit occurs in at most \(4h^2\) entries of \(A\): there are two orientations of its edge block, and one mirror for each variable slot.

## Exact threshold and circuit consequences

Set \(d=\kappa-(k-\tfrac12)h^2\). It is an integer because \(h\) is even. It is positive because \(\kappa\ge v h^2\) and \(k\le v\), and \(d\le m^2\) follows from \(\kappa\le10m_0^2\). By (1) and (2), \(R_{1,F}(A)<d-h^2/4\) when \(\omega(G)\ge k\), and \(R_{1,F}(A)>d+h^2/4\) when \(\omega(G)<k\). Exact padding carries the same strict gap to the output. In particular, an additive approximation to \(R_{r,F}(C)\) with error at most \(h^2/4\) on the projected matrices suffices to decide clique.

Apply the higher-rank exact-gap construction to \((A,d,r)\). Its binary output satisfies
\[
 R_{r,F}(C)-\left\lfloor\frac{N(N-r)}4\right\rfloor=R_{1,F}(A)-d,
 \qquad N=O(rm+q^rr^4).
\]
Only the unchanged copy of \(A\) in \(C\) depends on the graph bits. The borders of the higher-rank lift, the pure anchors, and the Walsh signs and trim count in the calibrator depend on \(m,d,r,q\) with \(d\) fixed above. Hence the composed map is a monotone projection with the same multiplicity bound. The power-of-two output dimensions and the anchor width in the lift ensure \(2r4^{\lceil(r+1)/2\rceil}\le N\) and \(r+1\le N\). Since \(2t\ge r+1\), the first branch of the Desk threshold applies. The field-uniform lift has the same projection property. [Higher-rank and field-uniform exact-gap proofs](exact-rigidity-padding.md)

Every circuit for the NEAR predicate on this projection image induces a CLIQUE circuit with the same gate set, size, and number of NOT gates. For FAR, one output NOT gives the CLIQUE circuit. This is a promise on the projected matrices, so it gives size information even without asking a monotone circuit to decide the full, unrestricted predicate. In particular, fixed-rank monotone NEAR circuits on the image inherit the exponential monotone CLIQUE bounds. For instance the robust-sunflower bound \(v^{\Omega(k)}\) at \(k=\lfloor v^{1/4}\rfloor\) gives \(\exp(\Omega(N^{1/20}\log N))\) as a bound in matrix order for fixed \(q,r\). The input representation contains \(N^2\) bits. The separate bounded-NOT bound of Amano and Maruoka also transfers at their clique size and NOT budget, with the one-output-NOT adjustment for FAR. [Cavalar, Kumar and Rossman](https://pmc.ncbi.nlm.nih.gov/articles/PMC9705498/) · [Amano and Maruoka](https://doi.org/10.1137/S0097539701396959)

A smaller monotone projection gives the depth-restricted consequence directly. Take \(A(x)=\operatorname{diag}(1,x_1,\dots,x_n)\). For every binary rectangular support its signed score on a diagonal target is at most one: with \(u\) selected rows and \(v\) selected columns the score is at most \(2\min(u,v)-uv\le1\), with empty rectangles handled separately. The leading one attains score one. Thus \(R_{1,F}(A(x))=\sum_i x_i\). Choosing the budget \(d=\lfloor n/2\rfloor\) gives strict majority as FAR, at \(N=\Theta(n)\) for fixed \(q,r\). The complementary predicate is NEAR. The Razborov–Smolensky depth-dependent exponential lower bound for majority in \(\mathrm{AC}^0[p]\), for each prime \(p\), transfers to the fixed-parameter rigidity predicates. For a lower bound stated with weak majority one can use odd \(n\). This transfer concerns unbounded fan-in AND, OR, MOD\(_p\) and NOT of constant depth. [Smolensky, Theorem 2 and corollary](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf)

For fixed finite \(F\) and target rank, the polynomial-time projection gives coNP-hardness of FAR on this promise. A rank factorization gives polynomially verifiable certificates on the near side. Unrestricted \(P/\mathrm{poly}\) circuits for FAR would imply \(\mathrm{NP}\subseteq P/\mathrm{poly}\) by the CLIQUE reduction.

Lean checks [the ideal signed rectangle threshold](SignedCliqueRectangle.lean) from the first section. Run that file in the pinned Lean environment to reproduce [the axiom audit](signed-clique-rectangle-audit.log). The Walsh realization, mirror anchor, parameter calibration and circuit consequences are given by the written argument.
