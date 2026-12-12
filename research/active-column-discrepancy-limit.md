# A limit on discrepancy proofs using a fixed active width

Let \(U\) be the set of \(m\times k\) Boolean tables with no empty row, with \(k\ge2\). Player \(a\) misses column \(a\). For a signed measure \(\xi\), write \(\tau=\xi(U)>0\) and \(\Delta=\max_C|\xi(C)|\) over all cylinder intersections. Assume \(\xi\) restricted to \(U\) is nonnegative. The signs and magnitudes outside \(U\) are arbitrary. Put \(Q=2^{k-1}\). Then

\[
 \frac{\Delta}{\tau}\ \ge\ 4^{-k}(1-1/Q)^m .
\tag{1}
\]

This gives an upper bound \(O(k+m/2^k)\) on the possible normalized discrepancy exponent for *any* such law. It does not assume a specific balanced block distribution or sparsity. This is an obstruction to a proof through the corresponding discrepancy, rather than a lower bound on the cover.

## A common family of individually sound exact sums

For each row \(i\), independently choose an odd pattern \(y_i\) uniformly from the \(Q\) choices. Define on raw row inputs

\[
 g_i(x)=[x=0]+[x=y_i],\qquad F(X)=\sum_i g_i(X_i).
\]

The coefficient of the full monomial in \([x=0]\) is \((-1)^k\), and that coefficient in \([x=y_i]\) is \((-1)^{k-|y_i|}\). They sum to zero. Thus \(F\) is an integer polynomial of degree at most \(k-1\) and is a sum of \(k\) local integers, by assigning each monomial to a missed column. Each \(g_i\) has coefficient norm at most \(2^{k+1}\) by expanding its two literal indicators. The test \(F=0\) is sound because the penalties are nonnegative and a zero row contributes one.

At every fixed positive input the probability of \(F=0\) over the public choice of patterns is at least \((1-1/Q)^m\). Integrate over \(\xi|_U\), which is nonnegative. Some choice has \(\xi([F=0])\ge\tau(1-1/Q)^m\). Any exact equality of a sum of local integers has \(|\xi([F=0])|\le4^k\Delta\). To see the latter, take a modulus larger than all \(|F|\) and expand the exact equality indicator in the finite Fourier basis. Every summand is a product of local unit phases. Split each phase into four signed real parts and represent each nonnegative part by its level sets. Each resulting integral is over cylinder indicators. This proves (1). [Exact-sum discrepancy reduction](ordered-rank-two-nof-clock.md#exact-sums-and-the-weight-of-a-sound-certificate)

## Quantifiers and the threshold-cover interpretation

The same averaged family gives a collection of at most

\[
 \left\lceil(mk\ln 2+1)(1-1/Q)^{-m}\right\rceil
\]

sound strict degree-\((k-1)\) thresholds \(1-F>0\) covering all the positive tables. Sample that many catalog entries independently and apply the union bound over at most \(2^{mk}\) inputs. This existence proof uses a public nonuniform catalog. Each entry can be stored in \(mk\) bits and has norm at most \(1+m2^{k+1}\). A separate expander-based catalog gives efficient succinct address decoding on this active width. [Near-full-read construction](ordered-rank-two-near-full-reads.md)

The cover transfers to any **public fixed choice of \(k\) active coordinates per row**, even if that choice differs across rows. All other cells are zero on the restricted cube. On the full cube each transferred test remains sound, because passing implies a nonzero entry among the chosen cells of every row. It still covers the positives on the restricted cube. The same discrepancy argument applies to the active-table view with one missed active cell per row. No instance-dependent choice of the active sets is given to the decoder.

In particular at \(m=2^B\) and raw degree cap \(d=B-c\), the ordinary restriction to \(k=d+1\) active cells per row has a sound cover with logarithm \(O(B+2^c)\) and polynomial coefficient norm in \(mB\). If \(c\le\log_2 B+O(1)\), this is a polynomial cover on the restriction and (1) gives at most \(O(B)\) normalized discrepancy exponent. A stronger lower bound in this regime must use more than the fixed-active-width reduction. The generalized inequality for sparse truncation concerns another route, where larger effective degree is replaced by a strictly smaller NOF-visible degree. [Distribution-free truncation barrier](signed-truncation-discrepancy-barrier.md)

The no-empty predicate is complemented set disjointness. The use of publicly missing row patterns goes back to the Grolmusz protocol; the bound here comes from averaging one common family of sound exact sums against an arbitrary law and using the phase estimate. The literature's logarithmically-many-parties protocol results concern communication cost. The inequality above controls the conditional discrepancy used by the clock argument. [Podolskii and Sherstov, section 4](https://arxiv.org/pdf/1711.10661#page=15)
