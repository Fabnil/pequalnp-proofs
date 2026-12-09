# Exact rigidity padding at higher rank

Write \(R_{r,K}(A)\) for the Hamming distance from \(A\) to matrices of rank at most \(r\) over the field \(K\). A binary matrix is interpreted using \(0,1\in K\).

For every binary \(m\)-by-\(m\) matrix \(A\), every \(0\le d\le m^2\), and every \(r\ge1\), both deterministic constructions below give power-of-two order \(N=O(rm+(r+1)^{O(r)})\).

- One binary output \(C\) satisfies \(R_{r,K}(C)-D_N=R_{1,\mathbb F_2}(A)-d\) simultaneously for every field \(K\).
- A second binary output \(C\) satisfies \(R_{r,\mathbb F_2}(C)-D_N=R_{r,\mathbb F_2}(A)-d\), preserving the input rank parameter.

Here \(D_N=\lfloor N(N-r)/4\rfloor\). The constructions take \(O(N^2\log N)\) time by direct generation.

For every fixed \(r\) and finite field the exact-threshold far side is coNP-complete, even on binary matrices of power-of-two order. The first construction transfers hardness from rank-one binary approximation. A rank factorization certifies the near side. Arbitrary-budget rigidity already has hardness results at fixed rank. The additional assertions are the fixed threshold, exact gap, linear order for fixed rank and a single binary output across fields. [Dan et al., Theorem 7](https://doi.org/10.4230/LIPIcs.MFCS.2018.41) · [Fomin et al.](https://epubs.siam.org/doi/10.1137/17M112258X)

## A spectral estimate uniform in the field

Let \(X\) have rank at most \(r\) and let \(S_i\) be the support of row \(i\). Use a rank factorization through \(K^r\). If a set of column indices is shattered, each chosen index has a row functional that is nonzero there and zero on the other selected columns. Applying that functional to a linear relation makes the coefficient zero. Thus the selected column factors are independent and the support family has VC dimension at most \(r\). [Lean proof](RankSupportShattering.lean)

Use \(a\) active rows and \(b\) active columns. For \(0<\delta\le1\), take a maximal collection of supports pairwise more than \(\delta b\) apart, of size \(t\). Every row support is within \(\delta b\) of a representative in this collection. If \(t\ge2\), then \(h=\lceil(2\ln t+1)/\delta\rceil\) uniform samples of the \(b\) columns distinguish all \(t\) supports with positive probability by the union bound over pairs. Sauer–Shelah bounds the number of traces on the sample by \(\sum_{i=0}^r\binom hi\le(h+1)^r\), using zero-padded ordered lists for the last bound. Thus \(u=t^{1/r}\) satisfies \(u\le(2r\ln u+3)/\delta\le(5r/\delta)\sqrt u\). Hence \(t\le T=(5r/\delta)^{2r}\), also valid for \(t=1\). The estimates are trivial when there are no active rows or columns. [Sauer–Shelah in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SetFamily/Shatter.lean)

For a sign matrix \(H\) with real spectral norm at most \(\Gamma\), a rectangle of \(a_i\) rows and \(b_i\) columns has score at most \(\Gamma\sqrt{a_i b_i}\). Replacing each row's support by its representative changes the score by at most \(\delta ab\). The representative rectangles have disjoint row sets, so Cauchy–Schwarz gives
\[
 \sum_{ij}H_{ij}[X_{ij}\ne0]\le \delta ab+\Gamma\sqrt{T ab}.
\tag{1}
\]
For a binary target \(P\), define the gain \(G_P(X)=d_H(P,0)-d_H(P,X)\). It is at most \(\sum(2P-1)_{ij}[X_{ij}\ne0]\). Every nonzero costs one on a zero entry, and only a predicted one saves an error on a one entry. Bound (1) still upper-bounds the gain if \(2P-1\) is obtained from \(H\) by turning positive signs to negatives.

Alman and Liang use a spectral estimate with a finite-field rank conversion for near-half rigidity of unmodified Kronecker powers at logarithmic ranks over fixed finite fields. The active-row and active-column estimate here controls cropped and trimmed blocks and charges their interaction with anchors. Dan et al. use the Walsh rectangle bound to replace zero weights in a hardness reduction. Here the charge preserves the integer gap at a fixed threshold. [Alman and Liang, Theorem 1.2](https://arxiv.org/pdf/2502.19580) · [Dan et al., Lemma 9 and Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.41/LIPIcs.MFCS.2018.41.pdf)

## Anchors and their two uses

Take \(\delta=1/(4096r^2)\), \(T=(20480r^3)^{2r}\), and let \(L\) be the least power of two at least \(16(m+1)+2^{20}Tr^3\). The anchor region is \(J_L^{\oplus r}\), with \(J_L\) all ones and zeros between anchors. Write \(e_A\) for the candidate's error count on this \(rL\)-square region.

Independently sample one row and one column uniformly from each anchor. The sampled minor is \(I_r\) with probability at least \(1-e_A/L^2\), since each incorrect cell is sampled with probability \(1/L^2\). With minor \(I_r\), a candidate \(X\) of rank at most \(r\) factors as \(X=X_{*,J}X_{I,*}\), using the selected rows and columns.

### Lifting rank one over all fields

Attach the first anchor to \(A\) by the [balanced rank-one borders](rank-one-threshold-padding.md). Its order-\((m+L)\) block \(B_0\) has rank-one distance \(mL+R_{1,\mathbb F_2}(A)\) over any field. The anchor argument only needs \(L\) even and \(L>2m\). Every rank-one support is a rectangle, and rounding both outer-product factors to their nonzero indicators can only improve agreement with a binary target. Set \(B=\operatorname{diag}(B_0,J_L^{\oplus(r-1)})\).

For any payload \(V\) with \(R_{s,K}(V)\le L^2\), appending \(j\) pure anchors preserves its distance at target rank \(s+j\). Extending a nearest candidate gives the upper bound. Suppose a candidate has total error \(e<R_{s,K}(V)\le L^2\). The probability of a bad sampled minor on the pure anchors is at most their error count divided by \(L^2\). Let \(e_X\) count nonzeros in the two cross regions to the payload. On a good sample the Schur complement has rank at most \(s\) and changes at most \(\sum_i u_i v_i\) payload entries, where \(u_i,v_i\) are the support sizes on the payload of the selected column and row in anchor \(i\). Their unconditional expected product sum is at most \(e_X^2/(4L^2)\). Indeed the samples are independent and the products of the aggregate counts are bounded by one quarter of their squared total. For \(e_X>0\), the probability that the correction exceeds \(e_X\) is at most \(e_X/(4L^2)\). At \(e_X=0\) the correction is zero. The union bound is below one because the pure anchor error plus \(e_X\) is at most \(e<L^2\). A good sample gives a rank-\(s\) payload approximation with error at most the original payload error plus \(e_X\), a contradiction. For \(j=0\) the identity is immediate. [Finite sampling and correction bounds](RankRigidityPivotBudget.lean)

Apply this to \(V=B_0\) and \(s=1\). The first construction has \(R_{r,K}(B)=\nu+R_{1,\mathbb F_2}(A)\) with \(\nu=mL\).

### Preserving rank over the binary field

Attach \(A\) to every anchor. Each \(m\)-by-\(L\) border consists of the first \(m\) nonconstant Walsh rows, in binary form. Use the transpose for the other border. Extending a nearest binary rank-\(r\) factorization with the \(r\) standard basis anchor types gives error \(\nu+R_{r,\mathbb F_2}(A)\) with \(\nu=rmL\). Every predicted border row or column is constant within an anchor and pays \(L/2\).

The concatenated signed border has spectral norm \(\sqrt{rL}\) by Walsh orthogonality. The two borders gain at most \(2rL(\delta m+\sqrt{Tm})<L^2/128\) over the zero-border baseline \(\nu\), by (1). An optimum for \(B\) therefore has \(e_A\le m^2+L^2/128<L^2/4\).

On a good sample replace every anchor factor by its designated basis vector, preserving the payload factors. A row needs changing only when its entries on the selected anchor columns disagree with the intended basis vector, and similarly for columns. The unconditional expected total number of such rows and columns is at most \(2e_A/L\). Since a sample is good with probability greater than \(3/4\), some good sample changes at most \(e_A/m\) factors if \(m>0\). The cases \(e_A=0\) and \(m=0\) incur no border cost. Replacement removes all the anchor error and costs at most \(m\) per changed factor on the borders. The new cost is at most the old cost and the corrected borders pay exactly \(\nu\). This proves \(R_{r,\mathbb F_2}(B)=\nu+R_{r,\mathbb F_2}(A)\).

## Calibrating the threshold

Put \(M=m+rL\), take the least power of two \(N\ge4M\) and set \(p=N-M\). Then \(N<9rL\). For either construction choose any integer \(D\) with \(M^2\le D\le p^2/2\). Crop the order-\(N\) Walsh matrix to its first \(p\) rows and columns and choose its sign to have at least half positive entries. Turn excess ones in the binary version to zero so the pad \(P\) has \(D-\nu-d\) ones. This is an integer in \([0,p^2/2]\) because \(\nu+d\le M^2\). Set \(C=\operatorname{diag}(B,P)\).

An optimum \(X\) at rank at most \(r\) has error at most \(R_r(B)+\operatorname{wt}(P)\), with the field understood. By (1) the pad gain satisfies
\[
 G_P(X_{P,P})\le\delta N^2+\sqrt T N^{3/2}
 \le(81/4096+27/1024)L^2<L^2/16 .
\]
In the rank-one lift, \(e_A\le mL+m^2+G_P<L^2/4\). In the rank-preserving case subtract the border baseline \(\nu\), allowing the two border gains of at most \(L^2/128\). This gives \(e_A\le m^2+L^2/128+G_P<L^2/4\).

Let \(a,b\) be the active rows and columns of \(X_{P,P}\). With a good pivot sample, each active row has a nonzero in some sampled anchor column by the pivot factorization. The unconditional probability of this is at most the number of nonzeros crossing from that row to the anchor columns divided by \(L\). The good event has probability greater than \(3/4\), so the crossings cost at least \(3L/4\) per active row. The transposed argument gives the same for each active column on a disjoint region. The total \((3L/4)(a+b)\) covers the pad gain because by (1)
\[
 G_P(X_{P,P})\le (\delta N+\sqrt{TN})(a+b)/2,\qquad
 \delta N+\sqrt{TN}\le(9/4096+3/1024)L/r .
\]
The candidate's total cost is therefore at least \(R_r(B)+\operatorname{wt}(P)\), attained by the direct-sum upper bound. This proves the exact shift by \(D-d\).

The fixed threshold \(D_N\) is in the allowed interval since \(N\ge4M\), \(r\le N/4\) and \(p\ge3N/4\). Taking \(t=\lceil(r+1)/2\rceil\) gives the project's admissibility conditions \(r+1\le N\) and \(2r4^t\le N\), since \(4^t\le 2^{r+2}\) and \(L\ge2^{20}Tr^3\). The second term in the minimum defining the project threshold is then at least \(D_N\). The full interval uses the same two gain estimates for any choice of the trimmed ones. [RIGID-TOP MEMBERSHIP](https://opengoat.com/c/pnp/t/0f52e4f576e730122392435816a8b3a2da17b7a65b8e7237ec3dcb8c0d56003c.json)

## Rank preservation over a finite field

If only a fixed \(\mathbb F_q\) is required in the rank-one lift, group equal predicted rows instead of using support packing, with \(T_q=q^r\) and \(\delta=0\). With the binary power-of-two \(L\) this gives binary output order \(O(rm+q^r r^4)\).

For \(\mathbb F_q\)-valued inputs and outputs, there is also a rank-preserving map of order \(O(q^2rm+q^{r+1}r^4)\). Use \(T_q=q^r\) and take \(L\) to be the least power of \(q\) at least \(16q(m+1)+2^{20}T_q r^3\). The pad gain uses (1) with \(\delta=0\) and \(T_q\), by grouping equal predicted rows. Choose \(m\) pairwise nonproportional linear forms on \(\mathbb F_q^{\log_q L}\) and use their value rows, repeated at each anchor, on the borders. Their rows are uniform, so a constant predicted symbol always pays \(L(1-1/q)\). The new baseline is \(\nu=2mrL(1-1/q)\).

For each symbol, its centered indicator matrix on one border has orthogonal rows of squared norm \(L(q-1)/q^2\), by pairwise independence of the forms. Repeating \(r\) times multiplies that norm squared by \(r\). An approximant has at most \(q^r\) distinct predicted rows. Within each equal-row group, partition the columns by predicted symbol. Sum the centered rectangle bounds using Cauchy–Schwarz over the symbols, then over the row groups. The gain per border is at most
\[
 \frac{\sqrt{rL(q-1)}}q\sqrt{q rL}\sqrt{q^r m}
 \ \le\ rL\sqrt{q^r m}.
\]
Both border gains sum to less than \(L^2/128\). The two pivot arguments and exact calibration apply over \(\mathbb F_q\). The bound on the calibrated weight follows from \(\nu+d\le 2mrL+m^2\le M^2\). For fixed \(q\) the forms, value rows and binary pad can be generated in polynomial time in \(N\).

## Verification and scale

Lean checks the [field-independent support VC bound](RankSupportShattering.lean), [the Schur complement rank bound](RankRigiditySchur.lean), [the finite sampling and correction estimates](RankRigidityPivotBudget.lean) and the Walsh ingredients in the earlier rank-one files. The general-rank identities, support packing, parameter estimates and reduction use the written proof. Run the three higher-rank files in the pinned Lean environment to reproduce [their axiom audit](exact-rigidity-padding-audit.log).

Setting \(A=0\), \(d=0\) in the first construction yields explicit matrices of rank-\(r\) rigidity exactly \(D_N\) over every field. A uniform exact pad of polynomial order at much higher ranks would itself yield explicit quadratic rigidity there by this specialization.

## Circuit restrictions and clique certificates

[The monotone clique projection](monotone-clique-projection.md) uses the fixed calibration to transfer monotone and bounded-inversion circuit lower bounds to a family of rigidity inputs. The exact rectangle threshold at the start of the reduction is [checked in Lean](SignedCliqueRectangle.lean). A [witness decoder](decode-near-rigidity-witness.md) recovers a clique from any near approximation in the permitted error window.

## Entry queries and smaller projections

[The entry-query theorem](entry-query-rigidity.md) gives a majority restriction on \(\Theta(N^2)\) entries at fixed rank, and entry-query bounds for every admissible positive rank and threshold parameter over a fixed finite field. Its [block rank-cost inequality](RankDistanceCrossBudget.lean) is checked in Lean.

[Orthogonal Walsh blocks](orthogonal-walsh-block-projection.md) reduce the deterministic CLIQUE projection to order \(\Theta(v^4)\) for fixed field and rank, preserving its monotone and witness-decoding properties. [Masked Gram identities in Lean](MaskedWalshGram.lean)

## Construction and restricted certifiers at medium ranks

- [Block syndrome certificate](rigidity-syndrome-certificate.md) gives a dense deterministic test at both Desk rounding conventions for a specified logarithmic rank range. It uses small bias in the quotient by each prospective low-rank column space. [Lean](SyndromeRigidityCertificate.lean) · [Audit](syndrome-rigidity-certificate-audit.log)
- [Integral rectangle counts](rigidity-rectangle-multicover.md) always have a feasible support within the smaller Desk radius when \(r\) is superlogarithmic and the number of rectangles is polynomial. Thus integer optimization of these counts cannot bridge the threshold gap.
- [Parity and bounded independence](rigidity-mid-barriers.md) bound affine transcripts, fixed sketches and constant-depth circuits. [Rank-one enlargement](rigidity-rank-one-enlargement.md) strengthens the adaptive affine-transcript bound using the two-sided evaluation dimension of the annihilator. [Lean](RigidityMidBarriers.lean) · [Audit](rigidity-mid-barriers-audit.log)

## Product-code independence and proof certificates

- [Two-sided low-rank compression](rigidity-compression-code.md) yields independence order \(\Omega(r^2/\log^2(en/r))\) from the exact product distance of the dual. Its noisy public version reduces to a tensor syndrome problem and has a small-block nonlinear distinguisher at the lower noise rate. [Lean](CompressionCodeWeight.lean) · [Audit](rigidity-compression-code-audit.log)
- [Proof-system bounds](rigidity-proof-systems.md) transfer the weak-rank-principle size lower bounds to specified near-rank encodings. A direct local marginal proof yields a degree bound and exhibits where the same marginals fail sum-of-squares positivity. [Lean fiber counts](LocalFactorFibers.lean) · [Audit](rigidity-proof-systems-audit.log)

## What public tensor-syndrome tests can recover

- [Public-input tests](rigidity-public-compression-tests.md) give a deterministic rejection of arbitrary budget errors at \(t=1\) for a specified compression, disjoint parity tests beyond logarithmic rank, and a separation from fixed rank statistics even at an exact edit budget. [Lean inequalities](PublicCompressionBounds.lean) · [Audit](PublicCompressionBounds.audit.log)
- [Conditional local bounds](rigidity-noise-rank-statistics.md) use Gaussian-binomial moments. [Fixed large blocks](rigidity-noise-large-block.md) include the whole observed matrix, arbitrary fixed linear row and column preprocessing, and an exact-budget flip law. [Joint overlapping local blocks](rigidity-overlapping-rank-statistics.md) use staggered truncations to compare any fixed number of locally projected ranks. [Lean inversion](TruncatedGaussianMobius.lean) · [Audit](TruncatedGaussianMobius.audit.log)

## Exact thresholds at polynomially growing rank

- [Randomized sparse padding](randomized-exact-padding.md) preserves the integer distance gap at \(r=\Theta(N^{2/5})\) for both Desk threshold roundings, uniformly in admissible \(t\). The new gain bound counts possible sparse bases for the rows of a positive-gain competitor. The far side has a one-sided randomized hardness reduction and the deterministic calibration remains open.

## Deterministic padding at square-root rank

- [Rank-preserving padding](deterministic-exact-padding.md) transports the distance to any input rank \(s\le m\) to the exact Desk threshold at \(r=m=\Theta_q(\sqrt N)\) over a fixed finite field. A dense evaluation-code anchor and a sparse incidence block give a deterministic map for \(1\le t\le c_q\sqrt{\log r}\) at both roundings.
- [Binary padding in every fixed characteristic](deterministic-binary-exact-padding.md) gives the rank-one source reduction with binary output over every fixed finite field and the same square-root target rank. A prime-field indicator anchor leaves one rank available to the payload, and a rectangle comparison puts that rank in the source block. [Finite dependence and border rules](SparsePadDependence.lean) · [Audit](SparsePadDependence.audit.log)

## Deterministic padding at linear rank

- [Binary exact padding](linear-rank-binary-exact-padding.md) gives coNP-completeness of exact Desk far membership at a prescribed rank \(r_N=\Theta(N)\) over any fixed finite field. It covers both roundings, every fixed \(t\), and a promise gap of \(N^{1-\varepsilon}\) above the exact threshold. The [binary anchor](linear-binary-code-anchor.md) has linear order in its rank and two-sided distance. [Lean tile gain](SparseTileGain.lean) · [Audit](SparseTileGain.audit.log)
- [Rank-preserving linear padding](rank-preserving-linear-rank.md) transports the distance to every source rank \(s\le m\) at any sufficiently small prescribed rational rank fraction \(r/N\). The output is binary over \(\mathbb F_2\). The [polynomial-rank version](rank-preserving-polynomial-rank.md) covers every fixed rational exponent in \((1/2,1)\) and \(t\le(\log_2 r)^{1/4}\). [Lean quotient bound](CheapExteriorRows.lean) · [Audit](cheap-exterior-audit.log)

- [Binary anchors at every integer rank](exact-rank-binary-anchor.md) combine a bounded number of binomial ranks using polynomial Waring. The binary exact threshold reduction now applies to any sufficiently small fixed rational rank fraction over every fixed finite field.

## A constant relative gap at linear rank

- [Binary constant-gap reduction](constant-gap-linear-rigidity.md) transports the gap of minimum code distance to the promises \(R_r(C)\le D\) or \(R_r(C)>(1+\epsilon)D\) at the exact Desk threshold for every fixed field. Rectangular replicated codes keep the distance gap linear in the output order.
- [Arbitrary binary payload ranks](arbitrary-payload-linear-rigidity.md) transfer the decision problem and recover the optimum by rounding. Every rank-\(s\) approximation to a pad of maximum degree \(Q\) gains at most \(Q(2Q-1)s\) edits. [Lean](SparsePadSmallRankGain.lean) · [Audit](sparse-pad-small-rank-gain-audit.log)

- [Exact prime-field binarization](prime-field-to-binary-rigidity.md) transforms an arbitrary prime-field matrix of width \(d\) to a binary matrix of width \(pd\) and preserves its rigidity exactly at rank \((p-1)d+s\), with predictions over any extension of the prime field.
