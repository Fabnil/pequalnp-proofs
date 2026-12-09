# Arbitrary payload ranks at the exact linear-rank threshold

Fix a finite field \(F=\mathbb F_q\), an integer \(t_0\ge1\), and an incidence field order \(Q\) as in the linear-rank reduction, using the every-rank anchor constants \(C_p,\delta\). For each \(1\le t\le t_0\), use either exact Desk rounding \(D=D_+\) or \(D=D_-\). At every admissible output order \(N\) divisible by \(2Q^2\), the rank \(r\) can be prescribed anywhere in \([t_0N/Q,2t_0N/Q]\). For example, one can use \(r=\lfloor\alpha N\rfloor\) on powers of two for any sufficiently small fixed positive rational \(\alpha\). [Linear-rank reduction](linear-rank-binary-exact-padding.md) · [Every-rank anchor](exact-rank-binary-anchor.md).

Given a binary \(m\times m\) matrix \(A\), an integer \(0\le s\le m\), and \(0\le d\le m^2\), there is a deterministic polynomial-time construction of a binary square matrix \(C\) of order \(N=\Theta(m^3)\) for which
\[
R_r(C)\le D\quad\iff\quad R_s(A)\le d.
\]
Both rigidity values are computed over \(F\). A general \(F\)-valued payload obeys the same estimates with an \(F\)-valued output. The binary claim allows any approximation rank \(s\) and every fixed odd characteristic.

## Gain from a bounded-degree pad

Let \(P\) be a binary matrix with at most \(Q\) ones in each row and each column. For a rank-at-most-\(s\) matrix \(Z\) over \(F\), write \(g_i=\operatorname{wt}(P_i)-\operatorname{dist}(P_i,Z_i)\) for the Hamming gain of row \(i\) over predicting zero. In a row with \(g_i>0\), let \(h_i\) be the number of true ones on the support of the prediction and \(v_i\) its support size. Then \(g_i\le 2h_i-v_i\le 2Q-v_i\), so \(v_i\le2Q-1\). Also \(g_i\le h_i\), since each improved entry must be one in the target.

Choose a basis for the span of the positive-gain predicted rows from among those rows. It has at most \(s\) rows, and the union of their supports has at most \((2Q-1)s\) columns. Every positive-gain predicted row is supported in that union. Each such column contains at most \(Q\) target ones, so \(\sum_{i:g_i>0}h_i\le Q(2Q-1)s\). Discarding the nonpositive gains shows
\[
\operatorname{dist}(P,Z)\ge\operatorname{wt}(P)-B_Qs,\qquad B_Q=Q(2Q-1).
\tag{1}
\]
Only the row and column degrees enter this estimate. Lean checks (1) with `Matrix.rank` and the signed Hamming gain over the zero prediction. The anchor repair and the reduction below are proved in the text. [Lean](SparsePadSmallRankGain.lean) · [Axiom audit](sparse-pad-small-rank-gain-audit.log).

## Preserve rank after isolating the anchor

Take an integer clone factor \(k\ge1\) and let \(A'=A\otimes\mathbf1_{k\times k}\) have order \(b=km\). Then \(R_s(A')=k^2R_s(A)\). An optimal prediction can be replicated for the upper bound. To prove the lower bound, sample one replica independently and uniformly from each source row and column of a rank-at-most-\(s\) prediction of \(A'\). The resulting matrix has rank at most \(s\), and its expected Hamming error on \(A\) is the original error divided by \(k^2\).

Take \(N\ge c b^2\) with \(c\) a sufficiently large constant and let \(M=N/4\) and \(n_P=N/2\). Choose an anchor \(J\) of order \(M\), exact rank \(a=r-s>0\), and relative distance \(\delta\) in both spaces. The bound \(r\le2t_0N/Q\) gives \(M\ge C_p a\). Use the tiled incidence pad of order \(n_P\) and trim it to weight \(K=D-k^2d\). The existing threshold estimates give \(D\le n_P Q\) and \(D\ge N(tQ/(16t_0)-1/2)\). With \(c\) large enough this gives \(0\le K\le n_P Q\). The output is \(C=\operatorname{diag}(J,A',P,0)\), where the final zero block has order \(M-b\).

An exact anchor, a closest rank-at-most-\(s\) payload, and a zero pad yield \(R_r(C)\le K+R_s(A')\). For a closest rank-at-most-\(r\) prediction \(Y\), its anchor errors \(E_J\) therefore satisfy \(E_J\le R_s(A')+G_r\), where the tiled-pad gain bound gives \(G_r<\delta^2M^2/(128r)\). Enlarge \(c\) so that \(R_s(A')\le b^2\le\delta^2M^2/(128r)\). It follows that \(E_J\le\delta^2M^2/(64r)\).

Discard the anchor rows with more than \(\delta M/(8r)\) errors on the anchor columns. At most \(\delta M/8\) are discarded, so the remaining target rows span the target row space by the column distance bound. Select \(a\) independent target rows among them. On the anchor columns, the union of the error supports of the selected rows has size at most \(a\delta M/(8r)\le\delta M/8\). The corresponding full predicted rows span an \(a\)-dimensional subspace \(W\), each of whose nonzero vectors has weight at least \(7\delta M/8\) on the anchor columns. This follows by comparing each combination to the nonzero corresponding combination of target rows.

Call a payload or pad row cheap if its predicted weight on anchor columns is less than \(\delta M/(4(s+1))\). If \(s+1\) independent cheap rows existed, their span would meet \(W\) nontrivially inside the row space of dimension at most \(r=a+s\). Every combination of those rows has weight less than \(\delta M/4\) on anchor columns, which contradicts the bound for \(W\).

Restrict \(Y\) to the payload and pad rows and columns and replace the expensive rows in this restriction by zero. Its rank is at most \(s\). The replacement adds at most \(\max(b,Q)\) errors per row since it creates at most one error per nonzero target entry. For sufficiently large \(c\), \(\delta M/(4(s+1))\ge\max(b,Q)\) because \(s\le m\le b\) and \(N\ge cb^2\). Each replacement is paid for by the errors of that row in the disjoint zero strip into the anchor. The resulting rank-at-most-\(s\) prediction on the two blocks therefore costs at most the original error. Its two diagonal restrictions cost at least \(R_s(A')\) and \(K-B_Qs\) respectively by (1). Together with the upper bound, this proves
\[
 K+k^2 R_s(A)-B_Qs\ \le\ R_r(C)\ \le\ K+k^2 R_s(A).
\tag{2}
\]

## Exact decision and value recovery

Use \(k=\lfloor\sqrt{B_Q m}\rfloor+1\). The gain error in (2) is strictly less than \(k^2\), and hence
\[
 R_s(A)=\left\lceil\frac{R_r(C)-K}{k^2}\right\rceil.
\]
The choice \(K=D-k^2d\) gives the claimed equivalence including at equality. Taking \(N\) as the least allowed order above \(\max(cb^2,2Q^2,N_0)\) gives \(N=\Theta(m^3)\), where \(N_0\) is a fixed constant ensuring the rank and threshold inequalities. Output order and clone factor depend only on the source order. All steps take polynomial time for fixed field and ratio parameters.

For smaller unamplified outputs one may take \(k=1\), giving \(N=\Theta(m^2)\) with additive distortion at most \(B_Qs\). For each fixed \(0<\varepsilon<1\), take \(k=m^u\) for an integer \(u\) with \(u/(u+1)>1-\varepsilon\). Every source no instance then satisfies \(R_r(C)>D+N^{1-\varepsilon}\) for sufficiently large \(m\), since its margin is at least \(k^2-B_Qm\). These bounds leave a constant-relative gap for variable-rank sources open.
