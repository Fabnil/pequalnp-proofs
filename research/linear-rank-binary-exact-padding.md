# Exact Desk threshold hardness at linear rank for binary matrices

Fix a finite field \(F=\mathbb F_q\) of characteristic \(p_0\) and an integer \(t_0\ge1\). Write \(R_s(B)\) for the Hamming distance of \(B\) to rank at most \(s\) over \(F\). There is a deterministic polynomial-time map from a binary \(m\times m\) matrix \(A\) and an integer \(0\le d\le m^2\) to a binary matrix \(C\) of power-of-two order \(N=\Theta_{q,t_0}(m^2)\) with
\[
 R_{r_N}(C)=D+R_1(A)-d,\qquad r_N=\Theta_{q,t_0}(N).
\]
Here \(r_N\) depends only on \(N,q,t_0\). For either selected rounding and each \(1\le t\le t_0\), \(D\) is the corresponding exact Desk threshold at \((N,r_N,t)\),
\[
\begin{aligned}
D_+&=\min\left(\left\lfloor\tfrac{N(N-r_N)}{4}\right\rfloor,
                  \left\lfloor\tfrac{Nt(N-r_N)}{2(r_N+1)}\right\rfloor\right),\\
D_-&=\left\lfloor\tfrac{N}{2}
        \min\left(\left\lfloor\tfrac{N-r_N}{2}\right\rfloor,
                  \left\lfloor\tfrac{t(N-r_N)}{r_N+1}\right\rfloor\right)\right\rfloor .
\end{aligned}
\]
In particular \(R_{r_N}(C)>D\) is coNP-complete on binary matrices of power-of-two order at this prescribed linear rank and any fixed \(t\). [Desk question](https://opengoat.com/c/pnp/t/0f52e4f576e730122392435816a8b3a2da17b7a65b8e7237ec3dcb8c0d56003c.json)

## Parameters and the matrix

Use the [linear-order binary anchor](linear-binary-code-anchor.md), with constant \(C_{p_0}\) and relative distance \(\delta=1/(4p_0)\) in both factor spaces. Put \(\eta=\delta^2/(8192t_0)\). Fix a power of two \(Q\) so large that
\[
 Q\ge \max(32t_0,4t_0\,4^{t_0},8C_{p_0}t_0,2/\eta),
 \qquad \log Q>8t_0\log(q)/\eta^2 .
\]
These constants are independent of the input. Take \(N\) to be the least power of two above \(\max(c m^2,2Q^2)\), where \(c\) is a sufficiently large fixed constant. Set \(M=N/4\) and \(n_P=N/2\). Let \(a=\binom{\ell+p_0-2}{p_0-1}\) be the first such rank at least \(t_0N/Q\), and \(r=r_N=a+1\). The ratio between successive binomial ranks tends to one, so for large \(m\)
\[
 t_0N/Q\le r\le 2t_0N/Q,\qquad r+1\le N,\qquad 2r\,4^t\le N .
\]
The order \(M\) is at least \(C_{p_0}a\), so we can construct a binary \(M\times M\) anchor \(J\) of rank \(a\) with the indicated row and column distances.

Let \(L=4(m+Q+1)\). Form the binary square \(B_0\) of order \(m+L\) with sign matrix
\[
 2B_0-1=\begin{pmatrix}2A-1 & \mathbf1_m z^{\mathsf T}\\
 z\mathbf1_m^{\mathsf T} & \mathbf1_{L\times L}\end{pmatrix},
\]
where \(z\in\{-1,1\}^L\) is balanced. For a binary matrix \(B\), let \(\sigma(B)\) be the largest sign sum of a rectangle in \(2B-1\), allowing the empty rectangle. It satisfies \(R_1(B)=\operatorname{wt}(B)-\sigma(B)\) over every field. A rank-one prediction has rectangular support, and predicting one throughout that support preserves its rank bound and can only improve agreement. If a maximizing rectangle for \(B_0\) selected at most \(m\) anchor lines in each direction, its score would be at most \(4m^2<L^2\). With more than \(m\) chosen in either direction, adding every missing anchor line in the opposite direction strictly raises the score, and then both directions must be full. The balanced borders contribute zero on those full sides. Thus
\[
 \sigma(B_0)=L^2+\sigma(A),\qquad R_1(B_0)=mL+R_1(A).
 \tag{1}
\]

Use a square pad \(P\) of order \(n_P\). Partition it along its diagonal into \(n_P/Q^2\) blocks of order \(Q^2\), with zeros elsewhere. In each block the rows are \((a',b')\in\mathbb F_Q^2\), the columns are \((x,y)\in\mathbb F_Q^2\), and there is a one iff \(y=a'x+b'\). Each row and column has weight \(Q\) and distinct rows in a block meet in at most one true column. Trim ones in a fixed order to the exact weight \(K=D-mL-d\). To check capacity, \(2t\le r+1\) gives the second term of both minima, and
\[
 N\left(\frac{tQ}{16t_0}-\frac12\right)
       \le D_-\le D_+\le \frac{NtQ}{2t_0}\le n_PQ .
\]
The lower bound uses \(N-r\ge N/2\) and \(r+1\le4t_0N/Q\). With \(c\) large and \(m\) large, \(K\ge0\). The block intersections and degree bounds survive trimming. Output \(C=\operatorname{diag}(J,B_0,P,0)\), where the last zero block fills the remaining \(M-m-L\) coordinates.

## The tiled pad has little low-rank gain

For a predicted pad row, its support score \(g_i\) is the number of nonzero predictions on ones minus the number on zeros. Its Hamming gain over the zero row is at most \(g_i\). In a dependence with nonzero coefficients on the selected rows, no column contains exactly one nonzero prediction among those rows. If a column has \(h\) true hits and \(v\) nonzero predictions, its support contribution is \(2h-v\le h(h-1)\). This is zero or negative for \(h\le1\), and for \(h\ge2\) follows from \(v\ge h\). The right side counts ordered pairs of distinct true hits. Only same-block pairs can meet at a true entry, and each pair meets at most once. Consequently a relation using \(b_j\) rows of block \(j\) has total support score at most \(\sum_j b_j(b_j-1)\). This bounds arbitrary predictions, including predictions coupling all the blocks. [Lean](SparseTileGain.lean) · [Axiom audit](SparseTileGain.audit.log)

Let \(k=\lfloor\eta Q\rfloor\), so \(\eta Q/2\le k\le Q\), and call a row high if \(g_i>2k-1\). If the predicted pad has rank at most \(r\), all subsets containing at most \(k\) high rows per block have distinct vector sums. A collision would give a relation supported on the nonempty symmetric difference, with coefficients \(1,-1\) and at most \(2k\) rows per block. The score bound would then be at most \(2k-1\) times the number of selected rows, contrary to every row being high. Here \(1,-1\) are both nonzero, including in characteristic two.

Write \(h_j\) for the number of high rows in block \(j\) and \(H=\sum_j h_j\). The number of these subsets is \(\prod_j J_k(h_j)\), where \(J_k(h)=\sum_{i=0}^k\binom hi\). The sequence \(\log J_k(h)\) is concave on the integers. The successive ratios before taking logs are \(1+J_{k-1}(h)/J_k(h)\). This equals two for \(h<k\), and for \(h\ge k\) the ratio is nonincreasing because each \(\binom hi/\binom hk\) with \(i<k\) is nonincreasing. The chord between \(0\) and \(Q^2\) and the binomial bound \(\binom{Q^2}{k}\ge (Q^2/k)^k\) imply
\[
 r\log q\ \ge\ \log\prod_j J_k(h_j)
 \ \ge\ \frac{H}{Q^2}\log\binom{Q^2}{k}
 \ \ge\ \frac{H\eta\log Q}{2Q}.
\]
The first inequality uses distinct sums in a row space of size at most \(q^r\). The choice of \(Q\) gives \(H<\eta n_P\). Every row gains at most \(Q\). The total Hamming gain of any rank-at-most-\(r\) prediction on the pad is therefore at most
\[
 G=3\eta n_P Q
   \le 48 t_0\eta M^2/r
   < \delta^2 M^2/(128r).
 \tag{2}
\]
Counting choices separately in all blocks allows \(Q\) to stay fixed as \(r\) grows linearly in \(N\).

## Off-diagonal changes cannot lower the optimum

An exact anchor, a nearest rank-one prediction for \(B_0\), and a zero pad give an upper bound \(R_r(C)\le R_1(B_0)+K\). In any optimum \(Y\), its error on the anchor square satisfies \(E_J\le R_1(B_0)+G\), since its pad restriction costs at least \(K-G\). By choosing \(c\) sufficiently large, \(R_1(B_0)\le mL+m^2\le \delta^2 M^2/(128r)\) for large \(m\). In fact \(mL+m^2=O(m^2)\) and \(M^2/r\ge NQ/(32t_0)\). Together with (2), this gives \(E_J\le\delta^2M^2/(64r)\).

Discard the target anchor rows with more than \(\delta M/(8r)\) discrepancies in the anchor columns. At most \(\delta M/8\) rows are discarded. The remaining rows span the target row space: a rank drop would give a nonzero column-space word supported on discarded rows, in conflict with column distance \(\delta M\). Choose \(a\) independent remaining rows. Every nonzero combination of their target rows has weight at least \(\delta M\); the union of the error supports of the chosen rows on the anchor columns has size at most \(a\delta M/(8r)\le\delta M/8\). Therefore the corresponding full predicted rows span an \(a\)-dimensional space \(W\) each of whose nonzero vectors has weight at least \(7\delta M/8\) on the anchor columns.

A row of \(Y\) from the \(B_0\) or \(P\) block is cheap if its restriction to the anchor columns has weight less than \(\delta M/4\). Two independent cheap rows would span a two-dimensional space meeting \(W\) nontrivially inside the row space of \(Y\), which has dimension at most \(a+1\). Their combinations have anchor weight less than \(\delta M/2\), so no such pair exists. Restrict \(Y\) to the \(B_0\) and \(P\) rows and columns and replace the other, expensive rows in that restriction by zero. The resulting prediction has rank at most one. Each replacement can add at most \(\max(m+L,Q)\) errors, which for large \(m\) is covered by the at least \(\delta M/4\) errors that the corresponding row of \(Y\) already makes in the zero strip into the anchor. The error of \(Y\) is thus at least \(R_1(\operatorname{diag}(B_0,P))\).

For completeness, the best rectangle score in the direct sum is \(\max(\sigma(B_0),\sigma(P))\). If the rectangle has internal scores \(g_0,g_P\) and one is nonpositive, its full score is at most the other score or zero. If both are positive, let \(u_i,v_i\) be the row and column counts in block \(i\). The off-diagonal penalty \(u_0v_P+u_Pv_0\) is at least \(2\sqrt{u_0v_0u_Pv_P}\ge2\sqrt{g_0g_P}\), so the full score is at most \(\max(g_0,g_P)\). The maximizing score of either block is achieved by a rectangle contained in that block. In \(P\) every positive rectangle of dimensions \(u,v\) has \(uv<2\min(uQ,vQ)\) by the degree bounds. It has fewer than \(2Q\) rows and its score is at most \(2Q^2<L^2\le\sigma(B_0)\). By (1),
\[
 R_r(C)=R_1(\operatorname{diag}(B_0,P))
       =K+R_1(B_0)
       =D+R_1(A)-d .
\]

## Complexity and scope

The output has \(N^2\) binary entries, polynomial in the source length \(m^2\). Its rank threshold and dimensions are fixed by source order, and the anchor and pad have deterministic polynomial-time algorithms. Any constant number of exceptional source sizes can be handled in the decision reduction by exact search and a pair of fixed larger yes and no instances from the construction. Equivalently, the algebraic construction can always choose \(N\) at least a sufficiently large constant to ensure the same estimates. The reduction gives the complementary equivalence \(R_r(C)\le D\) iff \(R_1(A)\le d\). Rank-one binary approximation is NP-hard, including on square matrices by zero padding, and the rectangle formula makes its optimum the same over every \(F\) considered here. A rank factorization over the fixed field is an NP certificate for the near predicate. [Dan et al., Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41)

The hardness survives an almost-linear additive gap. For every fixed \(0<\varepsilon<1\), the promise problem of distinguishing \(R_r(C)\le D\) from \(R_r(C)>D+N^{1-\varepsilon}\) is coNP-hard at the same prescribed ranks and exact thresholds. To see this, replace \(A\) by \(A\otimes\mathbf1_{k\times k}\). For any \(s\), this multiplies \(R_s(A)\) exactly by \(k^2\). Replicating a closest prediction gives the upper bound. For the lower bound, select a uniformly random replica of each original row and each original column of any rank-at-most-\(s\) prediction of the replicated matrix. The resulting submatrix still has rank at most \(s\), and its expected number of disagreements with \(A\) equals the original number divided by \(k^2\). Now use the construction on the replicated matrix and threshold \(k^2d\). The near side remains at most \(D\), and the far side gains at least \(k^2\). For \(k=m^u\) with fixed integer \(u/(u+1)>1-\varepsilon\), the output order \(N=\Theta((km)^2)\) makes \(k^2>N^{1-\varepsilon}\) for large \(m\).

Thus a polynomial-time exact membership algorithm for the entire far set at these ranks would give \(P=NP\). A useful natural subproperty can omit the far outputs of this reduction, so the membership hardness alone leaves that alternative open. The new ingredients relative to [square-root rank](deterministic-binary-exact-padding.md) are the linear-order binary anchor and a separate short-dependence quota in each incidence block. Lean checks the finite dependence bound for such blocks. The algebraic code construction, subset counting and exact reduction are given by the written proofs.

To reproduce the Lean audit, run this from the project's Lean directory with its declared toolchain and Mathlib available.

```sh
lake env sh -ec '
  source_dir="$PWD/../research"
  audit_dir=$(mktemp -d "$PWD/.lake/sparse-tile.XXXXXX")
  lean -R "$source_dir" -o "$audit_dir/SparsePadDependence.olean" \
    "$source_dir/SparsePadDependence.lean" >/dev/null
  LEAN_PATH="$audit_dir:$LEAN_PATH" lean "$source_dir/SparseTileGain.lean"
'
```
