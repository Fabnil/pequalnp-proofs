# Distinct monomials required by mixed threshold covers

On the raw \(m\times B\) Boolean cube, let \(U\) mean every row is nonempty. Suppose \(s\) certificates cover \(U\), each being an intersection of at most \(J\) real polynomial threshold tests and each accepting only tables in \(U\). Identify each score with its unique multilinear polynomial. Let \(N\) be the number of distinct nonconstant monomials in the union of the test supports. No symmetry, sign condition on coefficients, or restriction on which rows appear together is assumed.

For \(2\le k\le B\), put \(\ell_k=16(2^{k-1}-1)^2\) and \(w_k=\lfloor m/\ell_k\rfloor\). For every set \(A\subseteq[B]\) of size \(k\), at least one certificate has at least
\[
 \frac{w_k\log 2-k\log 4-\log s-O(J\log(N+2))}{\log 3}          \tag{1}
\]
distinct monomials whose set of used columns is exactly \(A\), counted in the union over the tests in that certificate. Positive lower bounds from (1) add over all choices of \(k\) and \(A\). If the scores are integer with absolute values bounded by \(W\ge1\), one can replace the last overhead in the numerator by \(J\log(1+H_W)\), where \(H_W=\sum_{i=1}^W1/i\).

## Correlation with a fixed hidden support

Fix \(A\), set every column outside \(A\) to zero, and view the remaining input in the \(k\)-player number-on-the-forehead model, with player \(j\) missing the \(j\)-th active column. A monomial omitting one of these columns is visible to some player. A monomial in the restricted score that uses every active column must have had set of used columns exactly \(A\) before restriction. For a single certificate, denote by \(h\) the number of distinct such monomials across all its tests. Split its integer scores as
\[
 P_a(X)=\sum_{j=1}^k f_{aj}(X_{\ne j})+\sum_{M\in\mathcal H}c_{aM}M(X),
 \qquad |\mathcal H|=h.
\]
The first sum includes the constant. The list \(\mathcal H\) is shared, allowing zero coefficients in individual tests.

For any signed measure \(\xi\), let \(\Delta=\max_C|\xi(C)|\), over cylinder intersections. As in the [signed truncation bound](signed-truncation-discrepancy-barrier.md#one-score-obstruction-for-arbitrary-locally-additive-approximations), express each strict threshold on integers in \([-W,W]\) as a Fourier sum of complex phases on this interval. The Fourier coefficient norm is at most \(1+H_W\). In the product expansion for at most \(J\) tests, the joint coefficients therefore have norm at most \((1+H_W)^J\). Fix one tuple of Fourier frequencies \(\theta_a\). The corresponding phase is a product of \(k\) locally visible phases times
\[
 \prod_{M\in\mathcal H}
 \left(1+\left(e^{\,i\sum_a\theta_a c_{aM}}-1\right)M(X)\right).
\]
Each monomial \(M\) takes values in \(\{0,1\}\), so the identity is exact. Expand this product. Its coefficient norm is at most \(3^h\). The product of any selected monomials is a cylinder intersection: it prescribes that a set of raw cells are one, and each cell is visible to some player since \(k\ge2\). Incorporate this product into the local phases without increasing any magnitude. Splitting each local complex function into its four nonnegative real and imaginary parts, then taking level sets, gives a bound \(4^k\Delta\) for the integral of such a product. Thus for the certificate event \(E\),
\[
              |\xi(E)|\le (1+H_W)^J\,3^h\,4^k\,\Delta.         \tag{2}
\]
The same hidden monomial in several tests costs only once. Lean checks the hidden-phase expansion, the \(3^h\) coefficient mass and the finite transfer from bounds for simultaneous activations to the full phase. The Fourier integral transfer and the discrepancy application are proved in the text. [Lean](HiddenPhaseExpansion.lean) · [Audit](hidden-phase-expansion-audit.log)

## From block discrepancy to support on all column sets

Draw \(w_k\) independent balanced Rao–Yehudayoff blocks of length \(\ell_k\), fill any remaining rows by fixed nonempty rows, and give each table the signed weight determined by the product of block answers, with sign \(+1\) on \(U\). The law has \(\xi(U)=2^{-w_k}\). The cylinder discrepancy is at most \(4^{-w_k}\). Fixing padding can delete variables, but any surviving invisible term must still have come from an original monomial with column support exactly \(A\), since all other columns were fixed to zero and the resulting term uses every active column. [Rao and Yehudayoff, Figure 1 and Appendix B](https://homes.cs.washington.edu/~anuprao/pubs/DiscrepancyProof.pdf) · [The block application](ordered-clock-linear-nof.md#conditional-discrepancy-on-all-yes-inputs)

Soundness gives \(\xi(E)=\Pr[E]\) for every certificate. Their cover contains \(U\), so some certificate has \(\xi(E)\ge2^{-w_k}/s\). Substitution in (2) proves (1) with harmonic overhead for bounded integer scores.

For arbitrary real coefficients, integerize once for each original score while keeping its nonconstant support. Include a constant if needed. With \(D\le N+1\) coefficients, take the finite system of signed unit-margin inequalities \(y_X P(X)\ge1\) on all raw tables. It is feasible by first perturbing the original constant down so originally zero scores are negative without changing positive signs, then scaling to unit margins. The signed constraint normals span \(\mathbb R^D\) by independence of distinct multilinear monomials on the cube. The polyhedron has no lines and therefore has a vertex. Solve \(D\) independent tight constraints at that vertex and clear their common denominator. Cramer's rule and the determinant bound \(D^{D/2}\) for matrices with entries of magnitude at most one give \(\log(W+1)=O(D\log(D+1))\) for the resulting score magnitude. Signs are preserved and no nonconstant monomials were introduced. Thus the harmonic overhead is \(O(J\log(N+2))\). With a degree cap \(d\) the same overhead is at most \(O(J(1+d\log(mB+1)))\).

## Two regimes

* When \(m=2^B\), \(s\) is polynomial in \(mB\), and \(J=O(1)\), one has \(N=\Omega(m(5/4)^B)\). If \(N\ge m(5/4)^B\) this already holds. Otherwise the overhead is \(O(B)\). For \(k\) in \([B/5-B^{2/3},B/5+B^{2/3}]\), \(w_k\) is exponential and (1) gives \(\Omega(m/4^k)\) for every \(k\)-set. Summing those disjoint support counts proves the claim, since \(4^{-k}\binom Bk/(5/4)^B\) is the mass of a \(\operatorname{Bin}(B,1/5)\) variable at \(k\), and the interval has probability \(1-o(1)\). The conclusion also holds for \(\log s+J\log(N+2)=o(2^{3B/5-2B^{2/3}})\). For example, \(\log s\le2^{(3/5-\varepsilon)B}\) suffices at fixed \(J\) and fixed \(\varepsilon>0\), under the same reduction to \(N<m(5/4)^B\).
* When \(m=B\to\infty\), \(s\) is polynomial in \(m\), and \(J=O(1)\), one has \(\log_2 N\ge \tfrac12 (\log_2 m)^2-O(\log m\,\log\log m)\). Write \(b=\log_2 m\), choose \(k=\lfloor b/2-2\log_2 b\rfloor\), and note \(w_k=\Omega(b^4)\). If \(N\ge2^{b^2/2}\) the claim already holds. Otherwise the real-weight overhead is \(O(b^2)\). Each of the \(\binom Bk\) sets contributes \(\Omega(b^4)\) distinct terms, with \(\binom Bk\ge(B/k)^k\). The resulting support is superpolynomial in the raw input length \(mB\).

These bounds use the positive raw \(0/1\) monomial basis, in which fixing inactive columns to zero deletes their terms. In a presentation with negated literals, the score \(1-\sum_i\prod_j(1-X_{ij})\) already uses only \(m\) nonconstant products. It expands into \(m(2^B-1)\) distinct nonconstant positive-basis monomials. Conventional threshold density often counts parity functions in a single sign representation. Here the counted basis and the number of conjunctive certificates are part of the model. [Sherstov, threshold density](https://web.cs.ucla.edu/~sherstov/pdf/hardest-hs.pdf#page=59) · [Clock application](clock-monomial-support-tradeoff.md)
