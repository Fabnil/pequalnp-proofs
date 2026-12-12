# Biasing the balanced disjointness law and a limit on degree truncation

Use \(k\ge2\) columns, with player \(j\) missing column \(j\). Let \(U\) mean that every row is nonempty. A block of \(\ell\) rows has one uniformly chosen special row, whose first \(k-1\) bits are zero. In all other rows sample those bits independently from Bernoulli biases \(q_j\in(0,1)\), conditioned separately in each row on being nonzero. Independently sample the last column with bias \(\eta\in(0,1/2]\). Write
\[
 a_j=1-q_j,\qquad A=\prod_{j<k}a_j,\qquad Q=\prod_{j<k}q_j,\qquad
 D=1-A,\qquad v=\frac{\eta}{1-\eta}.
\]
The unconditioned law has one possible zero row per block. Let \(\sigma(1)=1\) and \(\sigma(0)=-\eta/(1-\eta)\), where the argument is the special row's last bit. For independent blocks put \(H=\prod_b \sigma_b\). Thus \(\mathbb E\sigma=0\), \(\mathbb E\sigma^2=v\), and the all-yes event has probability \(\eta^w\) for \(w\) blocks. This is the biased version of Figure 1 in Rao and Yehudayoff. [Rao and Yehudayoff, Theorem 2.1 and Appendix B](https://homes.cs.washington.edu/~anuprao/pubs/DiscrepancyProof.pdf)

## A biased discrepancy estimate

For any cylinder intersection \(G\) and independent block lengths \(\ell_b\),
\[
 |\mathbb E[GH]|\le \prod_b \frac{C}{\sqrt{\ell_b}},
 \qquad C^2=\frac{v D(1-Q)}{A Q}.
 \tag{1}
\]
For \(q_j=\eta=1/2\) this gives \(C=2^{k-1}-1\).

For one preliminary column (\(k=2\)), the column consists of all ones except for its unique special row. Apply Cauchy–Schwarz to remove the cylinder independent of this column, and resample the column twice. The sign products cancel by \(\mathbb E\sigma=0\) when the special rows differ. Matching positions have probability \(1/\ell_b\) and contribute \(v\), giving the base case \(C^2=v\).

For the induction step, choose one preliminary column \(j\). In Appendix B's Cauchy–Schwarz argument the two copies of \(j\) are conditionally independent given all other columns. Write \(Z_b=1\) when their special rows differ on block \(b\). Given the other preliminary columns, both special positions are uniform over their candidate set consisting of the rows where these other preliminary columns are all zero. Indeed, on that set precisely one value in column \(j\) can be zero, every choice having the same product-law weight. Given the original special position, the candidate set size is \(1+\operatorname{Bin}(\ell_b-1,r_j)\), where
\[
 r_j = \frac{q_j A/a_j}{D}.
\]
The collision probability \(\Pr[Z_b=0]\) is the expectation of the reciprocal of this size, at most \(1/(\ell_b r_j)\).

Let \(R_b,R_b'\) be the difference sets in the two copies, where copy \(j\) has bit zero and copy \(j'\) has bit one, and vice versa. A different special position requires the first to fall in \(R_b\) and the second in \(R_b'\). Conditional on the first special position, membership in \(R_b\) off that point is independent with probability
\[
 s_j = \frac{q_j a_j(1-A/a_j)}{D}.
\]
To see this, the original bit \(j\) must be zero and the remaining preliminary bits must be nonzero at such a point. Once the remaining columns are nonzero in that row, the resampled bit \(j'\) has the original unconditioned bias \(q_j\). For \(Z_b=1\), the first special point is in \(R_b\). Therefore \(\mathbb E[Z_b/|R_b|]\le 1/(\ell_b s_j)\), by domination by the expectation of \(1/(1+\operatorname{Bin}(\ell_b-1,s_j))\). The same bound holds for \(R_b'\). These reciprocal binomial estimates follow by integrating \((1-p+pt)^{\ell_b-1}\) on \(0\le t\le1\).

Fix the two copies of \(j\), whether the special positions differ, and the remaining columns outside the difference sets. For \(Z_b=1\), the remaining preliminary columns in \(R_b\) have exactly one common zero position, and likewise for \(R_b'\). Each special position is uniform on its difference set, independently of the other. Conditional weights within the two difference sets are product weights in the remaining columns subject only to their respective unique common-zero conditions. This can be seen from the two-copy density \(\Pr(j,\text{rest})\Pr(j'\mid\text{rest})\): the conditional denominators for \(j'\) depend on the candidate set size, which is the number of outside candidates plus one in each difference set and hence is fixed by the conditioning. Every ordinary row in a difference set must have nonzero weight among the remaining preliminary columns. The last-column values remain independent. Apply the induction bound on the two disjoint subblocks of sizes \(|R_b|\) and \(|R_b'|\). For \(Z_b=0\), the sign factor is \(\sigma_b^2\) at the common position and has independent mean \(v\). Integrating these squares after the induction is legitimate since the induction bound is uniform in the outside bits. The squaring step is bounded blockwise by
\[
 \frac{v}{\ell_b r_j}+
 \mathbb E\left[\frac{Z_b C_{-j}^2}{\sqrt{|R_b|\,|R_b'|}}\right]
 \ \le\ \frac{v/r_j+C_{-j}^2/s_j}{\ell_b}.
\]
The inequality uses the arithmetic mean of the two reciprocal sizes. Block independence makes the resulting factors multiply. For \(C^2=v/r_j+C_{-j}^2/s_j\), multiplying by \(A Q/(vD)\) gives \(a_j Q/q_j\) plus the same normalized expression for the remaining columns. The base normalized value with one preliminary column is \(a_j\). Thus the normalized expression telescopes to \(1-Q\), proving (1).

## An intrinsic obstruction from a parity protocol

Let \(\lambda\) be the probability law obtained by weighting by \(|H|\) and normalizing by \((2\eta)^w\). Under \(\lambda\) the last bit of each special row is unbiased, while everything else has the original law. The sign of \(H\) is \((-1)^{\#\text{zero rows}}\).

For any nonzero pattern \(u\in\{0,1\}^k\), the Boolean polynomial \([x=0]+[x=u]\) over \(\mathbb F_2\) has degree at most \(k-1\). Both point indicators have the same top coefficient. Consequently
\[
 L_u(X)=(-1)^{\,\#\text{zero rows}+\#\text{rows of pattern }u}
\]
is a product of \(k\) local signs. Assign each monomial in the summed polynomial to a player missing one of its columns. Splitting into the \(2^k\) local-sign transcripts writes \(L_u\) as a signed sum of that many cylinder indicators. Lean checks the local parity decomposition even when the chosen nonzero pattern depends on the row. [Lean](ParityPatternProtocol.lean) · [Audit](parity-pattern-protocol-audit.log)

Take \(u=\mathbf1\). In every block's \(\ell_b-1\) ordinary rows, pattern \(u\) appears independently with probability \(r=\eta Q/D\). It cannot appear in a special row. Thus the normalized discrepancy of some cylinder satisfies
\[
 \frac{|\mathbb E[GH]|}{\eta^w}
 \ \ge\ 2^{w-k}\prod_b |1-2r|^{\ell_b-1}.
 \tag{2}
\]
For equal lengths \(\ell\), if \(r\ell\le (\ln2)/8\), then \(1-2r\ge e^{-4r}\) and (2) is at least \(2^{w/2-k}\). Therefore any exponentially small normalized cylinder discrepancy on these laws with \(w\gg k\) requires \(r=\Omega(1/\ell)\) regardless of the upper bound used. The same argument works for any fixed ordinary row pattern in place of \(\mathbf1\); one rare pattern suffices for a parity protocol with large correlation.

There is a distribution-free form of this obstruction. If the sign of a signed law is parity of the number of zero rows, and its absolute normalized law gives probability at most \(\varepsilon<1/2\) to seeing a fixed nonzero pattern anywhere, then some cylinder has correlation at least \(2^{-k}(1-2\varepsilon)\) times the total variation of the signed law. The product-law calculation above specifies when this precludes the stronger, all-yes-normalized discrepancy.

## Implication for truncating mixed scores

The absolute-law probability that the full-column monomial at an ordinary row is active is \(r\). For a fixed row in a block, that probability is \((1-1/\ell)r\) since it might be special. To reduce a score to a sum of locally visible polynomials by discarding every monomial using all \(k\) columns, coefficient norm \(W\) yields the usual expected absolute error bound \(W\max_M \mathbb E_\lambda M\), where \(M\) ranges over discarded monomials. On a law capable of small normalized discrepancy this parameter is at least a constant times \(W/\ell\). With \(\ell w\le m\), it cannot give superpolynomially small error in \(m\), even at \(W=1\). More specifically, after translating an absolute-law error back to the all-yes normalization, the factor is \(2^w\). The scale \(W/\ell\) cannot pay for that error for \(w=\omega(\log m)\).

The block-length condition derived from (1) has the same order whenever \(A\) is bounded below by a positive constant, as holds, for example, if \(\sum_{j<k}q_j\le1/2\). In fact
\[
 \frac{C^2}{\eta^2}\,r=\frac{1-Q}{(1-\eta)A},
\]
which is between \(1\) and \(2/A\). In this sparse regime the order \(1/r\) of the useful block length is therefore tight for these laws. A separate argument shows that uniform truncation of whole-column terms fails for arbitrary signed laws with small normalized cylinder discrepancy. [Distribution-free barrier](signed-truncation-discrepancy-barrier.md)

Changing the biases also cannot improve the guaranteed block length for the direct fixed-column application of (1). Indeed
\[
 \frac{C^2}{\eta^2}
   =\frac{(1/A-1)(1/Q-1)}{\eta(1-\eta)}
   \ \ge\ 4(2^{k-1}-1)^2 .
\]
Writing \(t_j=q_j/a_j\), the factors in the numerator are respectively the sums of \(\prod_{j\in S}t_j\) and its reciprocal over the \(2^{k-1}-1\) nonempty subsets \(S\) of the preliminary columns. Cauchy–Schwarz gives the inequality, and the fair biases attain equality. This comparison concerns the sufficient block-length estimate from (1), not the exact discrepancy at every bias.
