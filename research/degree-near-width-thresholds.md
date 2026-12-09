# Thresholds for read-once CNFs near the row width

Let \(U_{m,B}\) mean that all rows of an \(m\times B\) Boolean table are nonempty. A degree-\(d\) threshold accepts where a real multilinear polynomial of total degree at most \(d\) is strictly positive. Set \(0\le k<B\) and \(d=B-k-1\). Define
\[
 \mu_j=[t^j](1-t)^{B-k}(1+t)^k,\qquad
 T=\tfrac12\sum_{j=0}^{B}|\mu_j|,\qquad
 \Gamma=\tfrac12\min_{\deg R\le k,\ R(0)=1}
                \sum_{j=0}^{B}\binom Bj |R(j)|.
\]

**Theorem.** One row-additive degree-\(d\) threshold decides \(U_{m,B}\) exactly when \(m<\Gamma\). If \(m\ge T\), a single degree-\(d\) threshold is impossible even with arbitrary real coefficients and cross-row monomials. The cutoffs satisfy
\[
 \frac{2^{B-1}}{3^k\sqrt{\sum_{h=0}^k\binom Bh}}
 \le \Gamma\le T\le \frac{2^{B-1}}{\sqrt{\binom Bk}}.
\]
For fixed \(k\) the first impossible row count for arbitrary single thresholds is \(\Theta_k(2^B/B^{k/2})\). For \(k=1\) and even \(B\) it is exactly \(\binom{B-1}{B/2-1}\). At odd \(B=2q+1\) the additive cutoff is \(\Gamma=\frac12\binom Bq\) and \(T=\binom{B-1}{q}\). Cross-row terms reach \(m=\Gamma\) whenever \(\Gamma\) is an integer. [Odd-width construction](odd-threshold-at-fractional-bound.md)

## The row-additive cutoff

Let \(\Gamma'\) maximize \(f(0)\) over real \(f\) of degree at most \(d\) with \(0\le f(j)\le1\) for all \(1\le j\le B\). Evaluation on those \(B\) points is injective, so the optimum is attained. For \(m<\Gamma'\), the threshold \(a-\sum_i f(w_i)\), with \(m<a<f(0)\) and row weights \(w_i=\sum_j X_{ij}\), has the required signs. Even with several zero rows the sum is at least \(f(0)\). Conversely, average a row-additive score over row permutations and independent permutations of entries within each row. The average has the same positivity set as the original threshold if it decides \(U_{m,B}\). It is of the form \(a-\sum_i h(w_i)\). Write \(l=\min_{1\le j\le B}h(j)\) and \(u=\max_{1\le j\le B}h(j)\). The yes table with all row weights attaining \(u\) and the no table with one zero and all remaining weights attaining \(l\) give \(mu<a\le h(0)+(m-1)l\). If \(u=l\), the degree bound makes \(h\) constant, which contradicts these inequalities. Otherwise \(f=(h-l)/(u-l)\) is feasible and has \(f(0)>m\).

The finite linear program dual minimizes \(\sum_j (u_j)_+\) over weights \(u_1,\ldots,u_B\) representing evaluation at zero on every degree-\(d\) polynomial. Use one nonnegative multiplier per lower and upper bound, with signed difference \(u_j\). Extend by \(\nu_0=1\), \(\nu_j=-u_j\) for \(j>0\). The extended vector annihilates the power moments through degree \(d\), so its positive and negative masses coincide. The objective is half its absolute sum. The annihilator on \(0,\ldots,B\) consists of \(\nu_j=(-1)^j\binom Bj R(j)\) with \(\deg R\le k\). These vectors annihilate the moments by the \(B\)-th alternating difference, and the dimensions on both sides are \(B-d=k+1\). Normalizing \(\nu_0=1\) gives \(\Gamma'=\Gamma\).

## The integer exchange for arbitrary mixed terms

The generating polynomial for \(\mu\) has a root of order \(B-k=d+1\) at one and constant coefficient one. Applying \((t\,d/dt)^r\) at one gives \(\sum_j\mu_j j^r=0\) for \(0\le r\le d\). The negative part of \(\mu\) is a histogram of \(T\) nonzero weights. Its positive part is a histogram of \(T\) weights with exactly one zero. Pad them identically by nonzero rows if \(m>T\). Lean checks the equal power sums and the exact coefficients of the two histograms. [Lean](IntegerHistogramTrade.lean) · [Axiom audit](integer-histogram-trade-audit.log)

Under within-row symmetrization a product using \(r\) distinct bits of a row averages to \(\binom{w}{r}/\binom{B}{r}\), a polynomial of degree \(r\). After also symmetrizing the row labels, every monomial is a linear combination of expressions
\[
 F(a_1,\ldots,a_h)=\sum_{i_1,\ldots,i_h\text{ distinct}}
                         \prod_{b=1}^{h} w_{i_b}^{a_b},
 \qquad \sum_b a_b\le d.
\]
Each \(F\) is determined by \(M_a=\sum_i w_i^a\) for \(0\le a\le d\). Multiply \(F(a_1,\ldots,a_{h-1})\) by \(M_{a_h}\), then subtract one shorter sum for each collision of the last index with an earlier index. The collision merges \(a_h\) into the exponent of that earlier index. The degree budget stays unchanged, which proves the claim by induction from the empty list. Thus the averaged score takes equal values at the two histograms. A score deciding \(U_{m,B}\) would retain opposite signs after averaging. The same argument applies on a symmetry block conditional on fixed rows outside it. [Row moment recurrence](row-orbits-and-phase-obstruction.md#which-symmetric-scores-a-histogram-determines)

The minimum mass of an integer trade on the full raw \(B\)-bit patterns matching every degree-\(d\) moment is \(2^d\). Multiplying the trade pointwise by full parity changes its Fourier support from degrees at least \(d+1\) to degrees at most \(k\). A nonzero degree-\(k\) multilinear function is nonzero on at least \(2^{B-k}\) points. To see this for a nonconstant function, use a nonzero coordinate difference of degree at most \(k-1\), and count one nonzero endpoint in each fiber where that difference is nonzero. The base case is a nonzero constant. Integer values give absolute mass at least the support size. An alternating trade on a \((d+1)\)-dimensional subcube containing zero attains the bound. The weight histograms permit fractional mass per raw pattern because they average within rows.

## Size of the exchange and the even-width cutoff

Let \(W\sim\mathrm{Bin}(B,1/2)\). Write \(K_h(w)\) for the sum of size-\(h\) Walsh characters on a string of weight \(w\). These polynomials are orthogonal, \(\mathbb E K_h(W)^2=\binom Bh\), and \(K_h(0)=\binom Bh\). The expected parity of a fixed \(k\)-set conditional on weight \(j\) is \(K_k(j)/\binom Bk\). Counting by weight gives \(\mu_j=(-1)^j\binom Bj K_k(j)/\binom Bk\). Cauchy–Schwarz gives the upper bound on \(T\). Conversely, a degree-\(k\) polynomial \(R\) with \(R(0)=1\) has \(\|R\|_2\ge(\sum_{h=0}^k\binom Bh)^{-1/2}\) by expanding in this basis and applying Cauchy–Schwarz to evaluation at zero. Hypercontractivity and interpolation give \(\|R\|_2\le\|R\|_1^{1/3}\|R\|_4^{2/3}\le3^{k/3}\|R\|_1^{1/3}\|R\|_2^{2/3}\), with norms under \(W\). This proves the lower bound on \(\Gamma\). The integer trade is a feasible point for the dual, so \(\Gamma\le T\). [O'Donnell, hypercontractivity](https://www.cs.cmu.edu/~odonnell/boolean-analysis/lecture13.pdf#page=4)

For \(k=1\), minimizing over \(R(j)=1-aj\) is a weighted median problem for \(1/j\), with weights \(j\binom Bj=B\binom{B-1}{j-1}\) for \(j>0\). When \(B=2q\), \(a=1/q\) is a median choice and \(\binom Bj R(j)=\binom{B-1}{j}-\binom{B-1}{j-1}\). The absolute sum is twice the peak binomial coefficient by unimodality. This is also the absolute coefficient sum of the integer trade, so \(\Gamma=T=\binom{B-1}{q-1}\). When \(B=2q+1\), the median is \(a=1/(q+1)\). The nonnegative \(\binom Bj R(j)\) terms sum to \(2^{2q}-\frac{2q+1}{q+1}\frac{2^{2q}-\binom{2q}q}{2}\), and the signed total is \(2^{2q}/(q+1)\). Subtracting half the signed total gives \(\Gamma=\binom Bq/2\). The integer trade still has mass equal to the binomial peak \(\binom{2q}q\).

## A cover bound for clock comparisons with row symmetry

Take independent weights with probabilities \(\Pr(w=j)=(-\mu_j)_+/T\) and use independent uniform rows at those weights. A sound certificate may use any function of degree-\(d\) scores and of the entries outside a public row block \(I\). Suppose that for every fixing of those outside entries, each score is invariant under permuting the rows in \(I\) and independently permuting the entries within each of those rows. If every weight in the negative part of \(\mu\) occurs with its required multiplicity in \(I\), replace the selected rows by the positive histogram. The scores stay unchanged and a zero appears. Soundness forces rejection. For \(|I|\ge2T\), the required counts fit except with probability at most \(B\exp(-|I|/(8T))\) by a binomial lower-tail bound and a union bound over the \(B\) possible nonzero weights. For a single threshold it suffices that its positivity set has the stated symmetries, since averaging its score preserves that set.

The block may depend on the certificate. If each certificate has such a block of at least \(l\ge2T\) rows, a cover by \(s\) certificates requires \(\ln s\ge l/(8T)-\ln B\). Take \(k=3\), \(m=2^B\), and \(l=\lfloor m/2\rfloor\) as \(B\) grows. Then \(\ln s\ge\Omega(B^{3/2})\). A safe fixed-probe word over the two saturated unit shifts with product rank at least two on every table and at most \(d=B-4\) adaptive raw reads per letter inherits this bound for the polarity labelling tables with no empty rows by one if each suffix comparison obeys the block condition. Its suffix window of length \(L\) supplies a cover by at most \(L+1\) strict comparisons. Thus the binary address length is at least \(\Omega((\log(mB))^{3/2})\) for arbitrary state width and even nonuniform address decoding. The earlier general estimate is vacuous at these parameters. Polynomial-length clocks with four unread cells are already known on this family using row-dependent tests. Thus such clocks need comparisons that break the stated symmetry. [Suffix cover](threshold-cover-clock-converse.md#the-reverse-transfer-and-the-polynomial-regime) · [Clock construction](ordered-rank-two-growing-unread-guards.md) · [General lower bound](ordered-clock-linear-nof.md)

## Integer budgets on the feasible side

For fixed \(k\), when \(m<\Gamma\) there is a single integer threshold of coefficient norm \(m2^{O_k(B)}\). A vertex optimizer \(f\) of the bounded interpolation polytope fixes \(d+1=B-k\) distinct positive grid values \(A\) to zero or one. Write \(H=\{0,\ldots,B\}\setminus A\). For \(j\in H\), cancelling the full factorial products in Lagrange interpolation gives a common denominator dividing
\[
 \binom Bj\prod_{b\in H\setminus\{j\}}|j-b|.
\]
Indeed the basis term for \(a\in A\), up to sign, is \(\binom Ba/\binom Bj\) times \(\prod_{b\in H\setminus\{j\}}(a-b)/(j-b)\). Take the product \(D\) of the displayed denominators over \(j\in H\). It has \(\log_2 D=O_k(B)\). In the binomial basis \(\binom{w}{r}\), the coefficients of \(Df\) are forward differences of magnitude at most \(2^r D\Gamma\), since \(0\le f(j)\le1\) for \(j>0\) and \(f(0)=\Gamma\ge1\). On a raw row, \(\binom{w}{r}\) sums the monomials over size-\(r\) subsets. The row norm is at most \(3^B D\Gamma\). Use \(mD+1-\sum_i Df(w_i)\), which is positive exactly on \(U_{m,B}\).

For \(d\ge1\) the clock compilation gives state width \(O(V)\) and horizon \(O((m+1)V)\) for coefficient norm bound \(V\ge B+1\). If \(B=O(\log(m+1))\) and \(k\) is fixed, both are polynomial in the raw input length. For decoding, use public forward differences to locate the slot's row and degree, then unrank a size-\(r\) subset by binomial counts. This takes polynomial time in \(B+\log(m+1)\) given the public interpolation data. [Clock compilation](threshold-cover-clock-converse.md)

The classical Minsky–Papert lower bound also starts by averaging over the input symmetries and gives the benchmark degree \(\Omega(\min\{m,\sqrt B\})\). The integer exchange addresses the range \(m=2^{\Theta(B)}\), \(d=B-O(1)\). The quantitative cutoff, the cover bound and the budget analysis above are written proofs. In the unrestricted multi-comparison case, a sound test can split the positive permutation orbit even though it cannot accept the entire orbit. Equality of signed averages alone gives no bound on the positive part of the split. [Bun and Thaler, section 5.3](https://people.cs.georgetown.edu/jthaler/adegFnT.pdf#page=29)
