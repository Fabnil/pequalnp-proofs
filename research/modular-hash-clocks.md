# Modular hash comparison covers for bounded-read clocks

Let \(U(X)\) mean that all rows of the raw \(m\times B\) Boolean table \(X\) are nonempty. Fix \(B=m\) and a budget \(d\le m\). There is an absolute \(C\) such that for \(C\log(m+1)\le d\le m\), a safe word over the saturated unit shifts with one fixed probe, rank at least two on every table, and at most \(d\) raw reads per letter realizes \(U\) in either polarity. Its horizon \(T\) and chain width \(N+1\) satisfy
\[
\log(T+1),\ \log(N+1)=O\bigl(\log(m+1)(1+\log(m/d))\bigr).
\]
The read positions at each letter are fixed by its address. A deterministic decoder can obtain the address-dependent data and compute the letter in time polynomial in \(d+\log(T+1)+\log(m+1)\) with random access to raw cells. The input has \(m^2\) bits and a letter address has \(O(\log(T+1))\) bits.

The lower bound in [the bounded-read clock tradeoff](linear-read-clock-bound.md) gives the same order for the logarithm of the minimum horizon over this range, even with adaptive reads or unrestricted width. For fixed \(d=\lfloor\delta m\rfloor\) and \(0<\delta\le 1/2\), the exponent of the polynomial horizon is therefore of order \(\log(1/\delta)\) as \(\delta\) decreases.

## One-sided hash family

Use linear maps \(L_s:\mathbb F_2^B\to\mathbb F_2^h\) shared by all rows, and write \(F_s(x)=[L_s(x)=0]\). An empty row contributes \(F_s(0)=1\) for every seed. For every table with no empty row, the seed family will contain an \(s\) such that \(F_s(X_i)=0\) for all \(i\).

For a nonuniform construction, take \(h=\lceil\log_2(2m)\rceil\) and choose \(mB+1\) independent uniform binary matrices of size \(h\times B\). Any given nonzero row hashes to zero with probability \(2^{-h}\), so for any fixed nonempty-row table the probability that one random map fails to avoid zero on all rows is at most \(m2^{-h}\le 1/2\). The probability that at least one of the \(2^{mB}\) tables has no good seed is at most \(2^{mB}2^{-mB-1}<1\). Fix one successful list of public matrices for all inputs.

There is also an explicit seed family, with \(h=O(\log(m+1))\). Put \(q=2^h\ge4m\), let \(\mathbb F_q\subset\mathbb F_{q^2}\), and choose a basis \(1,u\) of the extension. A seed is \((z,t)\in\mathbb F_{q^2}\times\mathbb F_q\). Evaluate
\[
P_x(z)=\sum_{j=0}^{B-1}x_jz^j=a+bu,\qquad L_{z,t}(x)=a+bt .
\]
These maps are binary-linear. If \(x\ne0\), at most \(B-1\) of the outer evaluations are zero. At each nonzero outer evaluation, at most one \(t\) makes the inner value zero. Thus the bad fraction is at most \((B-1)/q^2+1/q<1/(2m)\) for \(B=m\). The union bound shows that the \(q^3\) seeds cover every nonempty-row table.

For deterministic generation of the fields in time polynomial in \(h\), take \(h\) to be the smallest power of two at least \(\lceil\log_2(4m)\rceil\). Starting from \(\mathbb F_2\), at every doubling use a quadratic \(Y^2+Y+a\) with \(a\) a basis element of absolute trace one. The trace is a nonzero binary-linear map since its defining polynomial is nonzero of degree less than the field size. The image of \(y\mapsto y^2+y\) is exactly the trace-zero subspace, since it is contained there and the kernel has size two. This proves irreducibility of the chosen quadratic and gives a deterministic search over the current basis. The resulting arithmetic and trace evaluation take polynomial time in \(h\). The number of seeds remains polynomial in \(m\).

This is the usual binary linear hash for a one-sided probabilistic polynomial for OR. The order of the read–horizon tradeoff comes from the block decomposition below and the comparison implementation with bounded local values. [Srinivasan et al., probabilistic degree of symmetric functions](https://arxiv.org/abs/1910.02465) · [Beigel and Tarui, modular-polynomial depth reduction](https://www.cs.umd.edu/~gasarch/TOPICS/ryan/acc.pdf)

## Modular block decomposition

Set \(k=\lceil\log_2(m+1)\rceil\), \(M=2^k\), and \(L=h+k-1\). Partition the columns into \(Q=\lceil B/b\rceil\) consecutive blocks, where \(b=\lfloor d/(2L)\rfloor\) and \(d\ge 2L\). For a row \(x\) and \(J\subseteq[Q]\), let \(x|_J\) set to zero every coordinate outside the blocks of \(J\). Define
\[
c_{s,A}(x)=\sum_{J\subseteq A}(-1)^{|A|-|J|}F_s(x|_J).
\]
Summing this identity over all \(A\subseteq[Q]\) gives \(F_s(x)\), since each proper \(J\) cancels by the alternating sum over its remaining blocks.

For each \(j\in A\), form \(v_j=L_s(x|_{\{j\}})\). Let \(V:\mathbb F_2^A\to\mathbb F_2^h\) have columns \(v_j\). By linearity, the subsets \(J\subseteq A\) contributing to \(c_{s,A}(x)\) are exactly the elements of \(\ker V\), with sign \((-1)^{|A|-|J|}\). If the kernel contains a vector of odd Hamming weight, adding this vector pairs the contributing elements with opposite signs. Otherwise every kernel vector is even, and the sum is \((-1)^{|A|}2^{|A|-\operatorname{rank}V}\). In either case \(c_{s,A}(x)\) is divisible by \(M\) whenever \(|A|\ge h+k\).

Consequently the residues \(r_{s,A}(x)\in[0,M-1]\) of \(c_{s,A}(x)\) for \(|A|\le L\) satisfy
\[
F_s(x)\equiv \sum_{A:\ |A|\le L} r_{s,A}(x)\pmod M.
\]
Computing one residue reads only the row positions in those \(A\) blocks, at most \(Lb\le d/2\). Gaussian elimination on the columns gives both the rank and a basis of the kernel. Testing each basis vector for odd weight suffices because weight modulo two is linear. The local arithmetic uses polynomial time in \(d+\log(B+1)+h+k\), with repeated squaring for \(z^j\) in the explicit field construction.

The same cutoff follows directly from Boolean multilinear degree. The even-parity indicator on a set \(S\) equals
\[
1+\sum_{\varnothing\ne A\subseteq S}(-1)^{|A|}2^{|A|-1}\prod_{a\in A}x_a .
\]
For the product of \(h\) even-parity indicators, a term with raw support of size \(a\) arises by picking nonempty terms of sizes \(j_1,\ldots,j_f\) from \(f\le h\) factors. Its coefficient is divisible by \(2^{\sum_i j_i-f}\), and the exponent is at least \(a-h\). Identifying repeated variables by \(x^2=x\) can only reduce the support size, so every coefficient above degree \(L\) is divisible by \(M\).

Write \(R=\sum_{j=0}^{L}\binom Qj\) for the number of retained block subsets. Since \(d\le B\) and \(d\ge2L\), we have \(b\ge d/(4L)\), \(2L\le Q\le4LB/d+1\), and
\[
R\ \le\ (L+1)(5\mathrm e B/d)^L .
\]
The bound follows from \(\binom Qj\le\binom QL\) for \(j\le L\le Q/2\), and \(\binom QL\le(\mathrm e Q/L)^L\). The subsets can be unranked by computing binomial coefficients. To choose the next selected block in lexicographic order, binary search the prefix of counts of the remaining combinations, using the identity that gives such a prefix as a difference of two binomial coefficients. This needs \(O(L\log(Q+1))\) iterations with numbers of \(O(\log(R+1))\) bits.

## Integer comparisons and clock bounds

For each seed let \(S_s(X)=\sum_{i=1}^m\sum_{|A|\le L}r_{s,A}(X_i)\) be an integer sum, and put \(H=mR(M-1)\). Its range is \([0,H]\). Its residue modulo \(M\) equals the number of rows that hash to zero, an integer in \([0,m]\) with \(m<M\). Thus for every seed, \(S_s(X)\equiv0\pmod M\) forces all images to be nonzero and implies \(U\). On every \(U\) table there is a seed achieving that congruence.

For each seed and each public integer \(v=0,\ldots,\lfloor H/M\rfloor\), use the single strict comparison
\[
1-(S_s(X)-Mv)^2>0.
\]
The comparison holds exactly at \(S_s(X)=Mv\), including the multiple zero. The comparison is sound on the full input cube, even for seeds that misclassify some individual nonempty rows. The full catalog covers \(U\).

To implement this comparison by signed unit terms, let \(D=Mv\) and let \(a_\beta\), \(\beta=1,\ldots,mR\), be its bounded local residues. Expand the score as
\[
1-D^2+\sum_\beta 2Da_\beta-\sum_{\beta,\gamma}a_\beta a_\gamma .
\]
Each nonnegative summand bounded by \(J\) can be replaced by the sum of indicators of its thresholds \(1,\ldots,J\), with the indicated sign. A pair product reads the union of its two residue masks, which has at most \(d\) raw cells even if it uses distinct rows. There are at most \(1+4H^2\) signed terms, including the public constant term, so all partial sums have absolute value at most \(1+4H^2\). Fixed-size padded lists can use \(H^2\) unit constant slots, \(2H(M-1)\) slots per residue, and \((M-1)^2\) slots per ordered pair. In each slot the raw read positions are determined by the address.

For the complementary catalog use one score \(1-\sum_jX_{ij}\) per row. It is positive exactly when that row is empty. Apply [the signed comparison excursion construction](threshold-cover-clock-converse.md) with \(W=\max(B+1,1+4H^2)\). Concatenate the two catalogs with a final ramp as in that construction, with exactly one catalog attaining the high level. Their order gives the two polarities. The construction uses a singleton start, forbids only the top state at the terminal layer, and achieves full rank at least two on every input. If the hash family size is \(a\), then the width is \(O(W)\) and the horizon is \(O((a(1+\lfloor H/M\rfloor)+m+1)W)\). For \(B=m\), \(a=m^{O(1)}\), \(M=O(m+1)\), and \(L=O(\log(m+1))\). Together with the bound on \(R\), this gives the claimed estimates.

The address decoder uses integer division to index the seed, multiple, residue or residue pair, and unary threshold slot. It uses the block subset unranking algorithm and the field and kernel computations above. Those costs are polynomial in the stated parameters. Neither the address nor the public parameters contain an input-dependent hash choice or a row witness.

### Sharing one squared sum per seed

The comparisons for one seed can use a single signed-height scan with all the multiple tests as designated endpoints. This removes one factor of \(mR\) from the upper bound. Write \(V=\lfloor H/M\rfloor\), \(p_v=1-(S_s-Mv)^2\) and
\[
p_{v+1}-p_v=2MS_s-(2v+1)M^2 .
\]
Use a common base level \(Z=16(H+M+B+1)^2\). Start the seed excursion at zero and ramp to \(2H^2+4\). Scan the pair products for \(-S_s^2\), encoding a negative unit by two down steps and zero by a down-up pair. Then ramp up by \(Z+2-(2H^2+4)\) steps. The resulting height is \(Z+2p_0\). No height before the ramp exceeds \(2H^2+4<Z\), and within the ramp the largest height is the endpoint.

For \(v<V\), first subtract \(2(2v+1)M^2\) steps, then add \(4MS_s\) steps using the unary positive residue terms. For fixed-length decoding, pad the subtraction to \((2V+1)M^2\) pairs with neutral down-up pairs. The positive slot scan uses \(2MH\) pairs, encoding a positive unit by two up steps and zero by a down-up pair. This reaches \(Z+2p_{v+1}\). The pair boundaries in the first scan are nonincreasing and in the second scan are nondecreasing. Every within-pair height is at most the larger adjacent pair-boundary height. Thus no intermediate exceeds the larger of \(Z+2p_v\) and \(Z+2p_{v+1}\). The largest decrease in any such update is at most \(2(2V+1)M^2+1\), including a neutral dip, and the initial endpoint is at least \(Z+2-2H^2\). This gives nonnegative heights throughout. Mirror the entire scan with opposite signs to return to zero.

The seed excursion peaks above \(Z\) exactly when at least one multiple matches, and then its peak is \(Z+2\). Its length is \(O((H+M+B)^2)\), since the initial scan uses \(H^2\) pairs and the update scans use \(O(V(MH+M^2))=O(H^2+HM)\) pairs in total. Each empty-row comparison can use a separate mirrored excursion, ramping to \(2B+4\), scanning \(-\sum_j X_{ij}\) in signed pairs, and then ramping to \(Z+2(1-\sum_j X_{ij})\) using a public ramp length. Its maximum is above \(Z\) exactly when the row is empty, and in that case equals \(Z+2\).

Concatenate the two catalogs in either order, put the probe at their interface, and append a ramp of length \(Z\). Use the states \(0,\ldots,Z+3\), singleton start and probe state \(3\), and forbidden terminal state \(Z+3\). Exactly one catalog has maximum \(Z+2\). The full span is \(Z+2\), so the full rank is two. If the first catalog peaks above \(Z\), the prefix clip sends the start to \(1\), while the suffix would send probe state \(3\) to the forbidden top. If the second catalog peaks above \(Z\), the prefix sends the start to the probe, and the suffix clips it to \(1\) before adding \(Z\). In both cases the actual start ends at \(Z+1\) and is safe. The ordering determines the probe polarity.

This schedule gives \(T=O((a+m+1)(H+M+B)^2)\) and \(N=O((H+M+B)^2)\). All update scans have a public common length, and the prefix and inverse scan positions use the same address-dependent data. With the nonuniform seed list at fixed \(\delta\), \(B=m\) and \(d=\lfloor\delta m\rfloor\), this gives \(T\le m^{4\log_2(1/\delta)+O(1)+o(1)}\), with an absolute \(O(1)\) term as \(\delta\) decreases. The explicit seed list retains the same order of growth for the exponent.

## Matching lower bound

Among singleton-row tables, any single row's one must be queried by at least one letter decoder. Otherwise removing that bit preserves the full word and hence the forced label. Sample all row positions independently and uniformly. For one decoder, fix the other rows and let \(q\) be the number of distinct positions visited in a given row on the transcript with that row empty. When the row is a random singleton, this decoder hits the one exactly with probability \(q/B\). It visits at least \(j\) positions of the row if the one is at the \(j\)-th of the \(q\) positions, and at least \(q\) if the one is anywhere else. The expected number of reads in the row is therefore at least \(q-q(q-1)/(2B)\ge q/2\). Summing over the rows, each \(d\)-read decoder finds at most \(2d/B\) singleton marks in expectation. Hence \(T\ge mB/(2d)\).

For the additional dependence on \(B/d\), use equation (1) in [the existing lower bound](linear-read-clock-bound.md) with \(k_0=\lfloor\frac12\log_2m-2\log_2\log_2m\rfloor\). At \(B=m\) its second term is \(o(1)\) whenever \(\log T=O(\log^2 m)\), since the exponent \(w\) is \(\Omega(\log^4m)\). The first term is bounded by \(T(d/B)^{k_0}\), so in this regime \(\log T\ge k_0\log(B/d)-O(1)\). If the logarithm lies above that regime, the claimed lower bound already follows since \(\log(B/d)\le\log m\). This proves the matching order throughout \(C\log(m+1)\le d\le m\).

The bound concerns the two fixed saturated shifts and a forced probe. It allows general local computations and mixed reads in the comparison terms. The row-local approximation used for a single exact score is outside the mechanism of this upper bound. The weighted modular equality uses a family of sound partial scores whose pair terms can read two distinct rows.

Lean checks cancellation and divisibility of the kernel character sum, Boolean-lattice reconstruction and truncation under its divisibility premise, exactness and soundness of the modular equality guard, and the arithmetic identity for adjacent scores. The hash constructions, decoder and read counts, and shared-square excursion are proved above. [Lean](ModularHashComparison.lean) · [Axiom audit](modular-hash-comparison-audit.log)
