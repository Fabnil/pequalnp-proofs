# The clock bound for letters that each use one row

Consider the same two saturated shifts, safety and full-rank-at-least-two promise, forbidden top state, and forced probe as in the [multiparty clock theorem](ordered-clock-linear-nof.md). Suppose every letter has one predetermined row in which all its adaptive reads occur. This row can depend on the address. There are at most \(d<B\) reads per letter, where \(B\) is the number of columns. Put \(k=d+1\) and \(Q=2^{k-1}=2^d\). Fix all columns after \(k\) to zero. Each signed height and score on this restriction is a constant plus a sum of row scores, each of degree at most \(k-1\). The estimates below apply to these scores with arbitrary real coefficients.

If the probe is forced to zero on the no-empty event, reserve \(r=4(Q-1)+1\) rows and write \(h=m-r\). For \(m\ge r\) its prefix length \(t\) satisfies
\[
 t\ \ge\ \frac{(Q/(Q-1))^h}{4(1+h/(Q-1))}.
 \tag{1}
\]
For opposite polarity, its suffix tests give
\[
 T-t+1\ \ge\ \frac{(Q/(Q-1))^m}{2(1+m/(Q-1))}.
 \tag{2}
\]
In either case the address length is \(\Omega(m/2^d)\) when \(m/2^d\) tends to infinity, including for \(d\) that grows with \(m\). The [near-full-read construction](ordered-rank-two-near-full-reads.md) at \(B=d+1\) uses letters of this form and has \(O(\log(m+1)+m/2^d)\) address bits. Together with the total query lower bound for reading the raw table, this gives the optimal order in the one-row-per-letter model at \(B=d+1\). In particular a family in this model has polynomial horizon in \(m\) exactly when \(m/2^d=O(\log(m+1))\).

## The density of a single sound row-additive threshold

Let \(F(x)=c+\sum_{i=1}^h f_i(x_i)\), with \(x_i\in\{0,1\}^k\) and every \(f_i\) of degree less than \(k\). Assume \(F\le0\) whenever some row is zero. For each row take its maximum value \(M_i\) on the full row cube. The global maximum is \(C=c+\sum_i M_i\). If \(C\le0\) the strict threshold accepts no table. Otherwise every maximizer of every row is nonzero by soundness. Setting row \(i\) to zero and maximizing all others gives \(M_i-f_i(0)\ge C\).

The sum of any row score of degree less than \(k\) is the same on odd rows and even rows, because every multilinear monomial misses at least one coordinate and pairing across that coordinate cancels. This applies to the nonnegative row deficit \(D_i(x)=M_i-f_i(x)\). Therefore
\[
 \sum_{x\text{ odd}}D_i(x)=\sum_{x\text{ even}}D_i(x)\ge D_i(0)\ge C.
\]
Draw all rows uniformly and independently from the \(Q\) odd patterns. Set \(V_i=\min(D_i(x_i)/C,1)\). The sum over odd rows of the truncated deficits is at least one, either because one deficit already reaches one or because truncation never changes a deficit. Thus \(\mathbb E V_i\ge 1/Q\). Every accepted input has \(\sum_i D_i(x_i)<C\), hence \(\sum_i V_i<1\).

Conditionally on the sampled rows draw independent Bernoulli variables with success probabilities \(V_i\). On an accepted input their sum has expectation less than one, so has probability at least \(1/2\) of being at most one. After integrating over the independent rows the Bernoulli variables remain independent, with success probabilities at least \(1/Q\). Coupling each to a Bernoulli of success probability \(1/Q\) using the same uniform variable bounds the unconditional probability that their sum is at most one. Consequently the fraction accepted under the odd-row product law is at most
\[
 \eta_h=2\Pr[\operatorname{Bin}(h,1/Q)\le1]
       =2(1-1/Q)^h(1+h/(Q-1)).
 \tag{3}
\]
In particular the exponent \(h/Q\) is attained up to constants by the sum of row indicators \(\mathbf 1[x_i=0]+\mathbf 1[x_i=w_i]\) for fixed odd \(w_i\), using strict threshold \(1/2\) minus that sum. Its exact accepted fraction is \((1-1/Q)^h\).

## A fixed reservoir removes the residual comparison

No intersection of \(J\) row-additive degree-\((k-1)\) comparisons computes the no-empty predicate on \(r>J^2(Q-1)\) rows. Comparisons may be made strict by shifting their scores on this finite domain. Suppose every positive table passes every comparison. For test \(j\) and row \(i\) let \(l_{j,i}\) and \(u_{j,i}\) be that test's minimum and maximum row scores on nonzero rows. Put \(\Delta_{j,i}=u_{j,i}-l_{j,i}\) and \(b_{j,i}=\max(0,l_{j,i}-f_{j,i}(0))\). The parity identity applied to the row score after subtracting \(l_{j,i}\) gives
\[
 b_{j,i}\le (Q-1)\Delta_{j,i}.
 \tag{4}
\]
Indeed all nonzero-row deviations from the minimum are nonnegative, and the \(Q-1\) nonzero even patterns each have deviation at most \(\Delta_{j,i}\). If the zero-row deficit is positive, it is at most the sum of those even deviations.

For each test mark the \(J(Q-1)\) rows with largest deficits \(b_{j,i}\), breaking ties by a fixed order. Choose a row \(i\) outside all marked lists, possible by the bound on \(r\), and set it to zero. For each test \(j\) with \(b_{j,i}>0\), assign \(Q-1\) of its marked rows to its own per-row maximizing values. Choose these sets disjointly in order over tests. At most \((J-1)(Q-1)\) marked rows can already be assigned, and all marked deficits dominate \(b_{j,i}\). By (4) the assigned rows for that test recover at least \(b_{j,i}\) over its positive minimum. All other rows besides \(i\) are nonzero, so they contribute no loss relative to that positive minimum. The minimum of each whole test over all positive tables is strictly positive by hypothesis and separability. Hence every test still passes a table with row \(i\) zero, a contradiction.

For the prefix clock polarity, the residual is the conjunction of two row-additive comparisons \(A\ge0\) and \(R>0\). Use the first \(r=4(Q-1)+1\) rows as the reservoir. For any fixed no-empty table on the remaining rows, the induced residual is sound for the reservoir's no-empty predicate. By the previous argument it fails on some no-empty reservoir table. Minimize the reservoir part of \(A\) over no-empty reservoir tables to give one fixed completion, and do the same for \(R\) to give another. The additivity ensures these two minimizers are independent of the free rows. At least one of them fails the residual for every no-empty free table, because one test fails at some positive reservoir filling and its own minimum can only lower its score. Completing with that minimizer makes a prefix peak necessary. For each prefix peak and each of the two fixed completions, the peak comparison is a sound row-additive threshold on the remaining rows. Thus \(2t\) such thresholds cover the no-empty free tables. Apply (3) and sum the masses to obtain (1). The other polarity uses only individually sound suffix comparisons, so (3) gives (2) directly.

## Why the single-threshold density proof needs the reservoir

A sound intersection of two row-additive degree-\((k-1)\) comparisons can accept every table in the odd-row product law. Let
\[
 g(x)=Q\mathbf 1[x=0]+\mathbf 1[x\text{ odd}].
\]
Its constant coefficient is \(Q\), its coefficient on a monomial of degree \(j\) with \(1\le j\le k\) is \((-1)^j(Q-2^{j-1})\), and the coefficient with \(j=k\) vanishes. Thus \(g\) is integer-valued of degree \(k-1\), and its values on the positive even patterns, odd patterns, and zero row are \(0,1,Q\), respectively.

Let \(F=\sum_{i=0}^{m-1}(Q+1)^i g(x_i)\) and \(A=\sum_{i=0}^{m-1}(Q+1)^i=((Q+1)^m-1)/Q\). The two strict comparisons \(2(F-A)+1>0\) and \(2(A-F)+1>0\) are equivalent to \(F=A\) because the scores are integers. All row values are legal base-\((Q+1)\) digits. Uniqueness of digits shows that the conjunction accepts precisely when every row is odd, giving soundness and density one on the odd-row law. The nonconstant monomial coefficients in each strict comparison have magnitude \(2(Q+1)^i (Q-2^{j-1})\) for degree \(1\le j<k\) in row \(i\). The constant terms are \(1\pm2(Q-1)A\). In particular all coefficients use \(O(m\log(Q+1))\) bits. The distinct reservoir minima account for this counterexample in the forward clock proof.
