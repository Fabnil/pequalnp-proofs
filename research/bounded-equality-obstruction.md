# Bounded integer equality scores are forced near an endpoint

For each row let \(F_i:\{0,1\}^B\to\mathbb Z\), with range of length at most the positive integer \(W\). Fix an integer \(t\). Suppose every table satisfying
\[
 \sum_{i=1}^m F_i(X_i)=t
\]
has all rows nonempty. Assume there is at least one satisfying table. Write \(L=\sum_i\min_x F_i(x)\) and \(U=\sum_i\max_x F_i(x)\). If \(m>3W\), then
\[
 \min(t-L,U-t)\le W(3W+1).
 \tag{1}
\]
No moment, parity, or prescribed residue assumptions are required. The feature values can have arbitrary integer offsets.

## Erasures and zero-sum subsequences

A list of integers in \([-W,W]\) of total \(T\) can be partitioned into zero-sum subsequences and at most \(2W+|T|\) leftover terms. First order the nonzero terms by taking a sign opposite the current partial sum whenever both signs remain, and either sign when that sum is zero. The partial sums stay in \([-W,W]\) until one sign is exhausted. The remaining terms move the partial sum monotonically to \(T\). All partial sums lie within an integer interval of length at most \(2W+|T|\). Remove any segment whose two endpoint sums agree and repeat. Each removed segment has sum zero and the remaining list's partial sums are among the original values. After the removals the remaining partial sums are distinct, so the number of leftover terms is at most the interval length. Zero terms may be removed separately.

Fix a satisfying table \(X\). For any table \(Y\), apply this partition to the differences \(F_i(Y_i)-F_i(X_i)\). Replacing in \(X\) the rows in any zero-sum subsequence by the corresponding rows of \(Y\) preserves the equality. Consequently such a subsequence cannot use a zero row of \(Y\). All zero rows of \(Y\) lie among the leftovers, giving the pointwise necessary inequality
\[
 \#\{i:Y_i=0\}\le 2W+\left|\sum_i F_i(Y_i)-t\right|.
 \tag{2}
\]

If \(t\) is farther than \(W(3W+1)\) from both endpoints, set any \(3W+1\) rows of \(Y\) to zero. With these rows fixed, the attainable minimum and maximum shift by at most \(W(3W+1)\), so still bracket \(t\). Starting with all remaining rows at their minima, change each in order to its maximum. Each sum increases by at most \(W\), so some choice gives a sum within \(W\) of \(t\). Inequality (2) would give at most \(3W\) empty rows, contradicting the fixed erasures. This proves (1).

## Density under a common nonempty product law

Suppose every feature has raw degree at most \(s<B\). Since a satisfying table exists, each feature is nonconstant, as a row with a constant feature could be erased without changing the sum. Each upper or lower row deficit is therefore a nonzero degree-at-most-\(s\) polynomial. Its support on the raw cube has size at least \(2^{B-s}\). To see that support bound, take a variable on which a nonconstant polynomial depends. The difference of its two restrictions is nonzero with degree one lower, and every supporting input of the difference supplies a supporting input of the original. Induct, doubling for an independent variable and handling a nonzero constant directly.

Let \(\rho\) be any common row law giving weight at least one half to the uniform law on nonzero rows, with independent rows. Let \(\beta=(2^{B-s}-1)/(2(2^B-1))\). For either endpoint, the independent truncated deficits \(V_i\) have means at least \(\beta\): each deficit is a nonnegative integer and it is nonzero at that fraction of the row law. For the endpoint in (1), satisfaction requires \(\sum_i V_i\le W(3W+1)\). Using \(e^{-v}\le1-(1-e^{-1})v\) for \(0\le v\le1\) and Markov's inequality gives
\[
 \Pr_{\rho^{\otimes m}}\left[\sum_i F_i(X_i)=t\right]
 \le \exp\!\left(W(3W+1)-(1-e^{-1})m\beta\right).
\]
If a selected subset of rows has range bounds at most \(W\), fix all other rows to nonempty values and apply the same bound with that subset size in place of \(m\). This allows arbitrarily large feature ranges on the other rows.

A mixed square score \(1-(\sum_iF_i(X_i)-t)^2\) makes exactly this comparison, and has degree at most \(2s\). For \(s\le(B-c)/2\), \(m\) of order \(2^B\), and \(W\) polynomial in \(B\), its sound accepted mass is at most \(\exp(-\Omega(m2^{-s}))\). More generally, escaping this exponent requires some row feature range at least of order \(\sqrt{m2^{-s}}\), or a comparable obstruction after conditioning if most ranges are small. This concerns exact equalities over bounded integer summaries. The degree argument is separate from the [modular obstruction](scalar-product-obstruction.md), and all arguments here are proved in text.

## Linear range cost under the truncated-deficit law

Put \(q=3W+1\), and assume \(m>2Wq\). Let \(p(X)=\Phi(\sum_i F_i(X_i))\) be any sound score with a strict positivity test. The function \(\Phi\) can be arbitrary. Each accepted aggregate value is a sound equality fiber. If there is an accepted table, all the row features are nonconstant, and hence \(U-L\ge m>2Wq\). The endpoint bands in (1) are disjoint.

For the upper band let \(d_i=\max_xF_i(x)-F_i(0)\), and let \(S_*\) be a set of \(q\) rows with smallest \(d_i\). If an accepted target \(t\) is in the upper band, then
\[
 U-t<\sum_{i\in S_*}d_i.
\]
Otherwise, after fixing \(S_*\) to zero, the attainable maximum is still at least \(t\). The attainable minimum is at most \(L+Wq<t\) because the other band is disjoint. The crossing argument in (1) then contradicts (2). In particular, if any upper-band target is accepted, the \(q\)-th smallest deficit \(w\) is positive, and every accepted upper-band table has total upper deficit below \(qw\). At least \(m-q+1\) rows have \(d_i\ge w\). For these rows divide their upper deficits by \(w\), obtaining nonnegative degree-at-most-\(s\) polynomials which are at least one at zero.

Use the [common truncated-deficit law](row-additive-threshold-truncation.md) on nonzero rows. Let \(\eta_s\) be the larger of \(1/(2(2^B-1))\) and its displayed truncated-deficit mean bound for degree \(s\), using the latter term only if \(s\le B-2\). The first term follows by parity cancellation and truncation on the odd rows, which have mass at least \(1/(2(2^B-1))\) each. Under the product law, accepting any upper-band value requires the sum of the truncated normalized deficits on the \(m-q+1\) rows to be at most \(q\). The same argument occurs at the lower endpoint. Therefore the entire score, including a union of arbitrarily many accepted aggregate values, satisfies
\[
 \Pr[p>0]\le 2\exp\!\left(q-(1-e^{-1})(m-q+1)\eta_s\right).
\]
The dependence on \(W\) in this exponent is linear. The estimate remains useful when \(s=B-c\), at the scale of the matched row-additive lower bound for \(c=2\).
