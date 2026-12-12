# Entropy bounds for additive summaries and a mixed threshold separation

A test on \(m\) rows of \(B\) Boolean cells is sound if any accepted table has no zero row. Consider tests whose label is an arbitrary function of an integer aggregate \(\sum_i F_i(X_i)\in\mathbb Z^r\). Each coordinate of \(F_i\) may have a different integer offset and has range length at most \(W\). Its Boolean degree is at most \(s<B\). The coordinate budget enters the following new bound through the logarithm of the size of the aggregate range. In particular, this deals with \(W\) polynomial in the entire input length, which can be too large for the [facet bound](low-rank-aggregate-obstruction.md).

## An entropy lemma for signed trades

Let \(Z_1,\ldots,Z_n\) be independent units. The law of unit \(i\) is a uniform choice from the multiset \(z_{i,1},\ldots,z_{i,L}\) of good inputs. Let \(H_i\) take values in an abelian group and set \(S=\sum_i H_i(Z_i)\). Assume that for each unit there is a bad input \(b_i\) and signed integers \(\epsilon_{i,j}\in\{-1,1\}\) with
\[
 \sum_j\epsilon_{i,j}=1,\qquad
 H_i(b_i)=\sum_j\epsilon_{i,j}H_i(z_{i,j}).
\]
Let \(P\) denote the law of \(S\), and let \(P^{i\to b_i}\) denote that law when the \(i\)-th input is fixed to \(b_i\). Then for some \(i\),
\[
 \left\|P-P^{i\to b_i}\right\|_{\rm TV}
 \le (2L+1)\sqrt{\frac{H(S)}{2n}},
 \tag{1}
\]
where \(H\) is discrete Shannon entropy in nats.

Indeed, take \(J_i\) the independent uniform latent indices of the samples, so repeated multiset entries are allowed. Independence and conditional-entropy subadditivity give \(\sum_i I(J_i;S)\le H(S)\). Choose \(i\) attaining \(I(J_i;S)\le H(S)/n\). Write \(P_*\) for the law of \(\sum_{h\ne i}H_h(Z_h)\), and \(v_j=H_i(z_{i,j})\), \(u=H_i(b_i)\). For each \(j\), let \(\gamma_j=\|P-(P_*+v_j)\|_{\rm TV}\). Pinsker and Cauchy–Schwarz give
\[
 \bar\gamma:=L^{-1}\sum_j\gamma_j
 \le \sqrt{I(J_i;S)/2}.
\]
Choose \(a\) with \(\gamma_a\le\bar\gamma\). The norm of the difference between \(P_*+v_j\) and \(P_*+v_a\) is at most \(\gamma_j+\gamma_a\). Total variation is invariant under common translation. Starting at \(v_a\), add the signed differences \(\epsilon_{i,j}(v_j-v_a)\) one at a time. Their final value is \(u\), and either sign of a translation has the same total-variation cost. A triangle inequality gives
\[
 \|P-(P_*+u)\|_{\rm TV}\le \gamma_a+\sum_j(\gamma_j+\gamma_a)
 \le(2L+1)\bar\gamma .
\]
This gives (1). Entropy, mutual information and Pinsker are standard. Lean checks the signed translation step as a finite inequality for a symmetric subadditive cost on an additive group. [Lean](AffineTradeTranslation.lean) · [Audit](affine-trade-translation-audit.log) · [Green, Manners and Tao, Sumsets and entropy revisited](https://onlinelibrary.wiley.com/doi/10.1002/rsa.21252)

Suppose the full input consists of \(n\) independent good units and each bad unit contains a zero row. If \(H_i\in\mathbb Z^r\) has coordinate ranges of length at most \(D\), take
\[
 h=\max\{1,\lceil 2(2L+1)^2 r\ln(nD+1)\rceil\}.
\]
Each disjoint block of \(h\) units has aggregate entropy at most \(r\ln(nD+1)\), so (1) compares its aggregate with a one-bad-unit law at TV at most \(1/2\). Call a block aggregate safe if it cannot be realized on that block by any assignment containing a zero row. The one-bad-unit aggregate has no mass on these safe values. Thus on the good law the safe values of each block have mass at most \(1/2\). An accepted whole input must have a safe aggregate in each block, since replacing just one block by a bad input with the same aggregate preserves the test. The blocks are independent. This proves the bound \(2^{-\lfloor n/h\rfloor}\) for any sound target set. It uses neither a convexity condition on the targets nor probabilities on the bad domain.

For a first application to single rows, take the good multiset consisting of all nonzero rows on an \(s+1\) coordinate subcube through zero. The alternating sum of \(F_i\) over the subcube vanishes by the degree bound: a monomial misses a coordinate, and flipping that coordinate cancels its terms. Thus \(F_i(0)\) is the affine combination of the good \(F_i(x)\) with coefficient \((-1)^{|x|+1}\). Use (1) with \(L=2^{s+1}-1\), \(D=W\), \(n=m\). This gives, for that fixed product law on nonzero tables, a density bound of order \(\exp(-\Omega(m/(4^s r\log(mW+1))))\) once the exponent grows. It applies also to vector equality, congruence, or arbitrary membership tests on the summaries.

## One quartic threshold beats every small aggregate cover

For a separation that permits a sound replacement to enlarge the accepting set, use \(m=2n\) rows paired in advance, and the degree-four integer threshold
\[
 1-\sum_{\rm pairs\ (x,y)}
    \left(1-\sum_{j=1}^B x_j y_j\right)^2 >0.
 \tag{2}
\]
Its coefficient norm is \(O(mB^2)\). It is sound, since a zero row in any pair contributes penalty one. It accepts exactly the tables where the two rows of each pair intersect in precisely one bit. This can be compiled into one threshold excursion. [Clock compilation](threshold-cover-clock-converse.md)

Use the following fixed law on good pairs. Take \(k=s+1\) active coordinates, \(e\) a fixed singleton in that subcube, and for each active nonzero \(x\) choose a singleton \(u_x\) in its support. Put \(v_x=e\lor u_x\). Take the uniform multiset of triples of pairs
\[
 (x,u_x),\quad(v_x,u_x),\quad(v_x,e)
 \qquad (x\ne0).
\]
Every listed pair intersects in one bit, so (2) accepts with probability one. The distribution is independent across pairs and independent of all summaries.

For a pair summary \(H_i(x,y)=F_{2i-1}(x)+F_{2i}(y)\), direct cancellation gives
\[
 H_i(x,u_x)-H_i(v_x,u_x)+H_i(v_x,e)=H_i(x,e).
\]
Now multiply by \((-1)^{|x|+1}\) and sum over the nonzero active \(x\). The signs sum to one and the row degree bound gives the alternating identity for \(F_{2i-1}\). The result is \(H_i(0,e)\). Thus the bad pair \((0,e)\) satisfies the trade hypothesis for the very same good multiset of length \(L=3(2^{s+1}-1)\). Apply the block bound with \(D=2W\). Every sound aggregate test has acceptance at most \(2^{-\lfloor n/h\rfloor}\), where
\[
 h=\max\{1,\lceil 2(2L+1)^2 r\ln(mW+1)\rceil\}.
\]
Consequently covering the accepting set of (2) by sound tests in this model requires at least \(2^{\lfloor n/h\rfloor}\) tests. The tests may freely accept other no-empty tables. At \(m=2^B\), \(W\le(mB)^C\), \(s\le(1/2-\varepsilon)B\), and bounded or polynomial-in-\(B\) \(r\), this is a superpolynomial lower bound in the \(mB\) raw input bits. For fixed \(s\) it even permits \(r\le m^{1-\varepsilon}\) with \(W\) polynomial. For the degree regime of quadratic combinations of summaries, set \(s=\lfloor(B-c)/2\rfloor\). The exponent is of order at least \(2^c/(r B)\) when \(2^c/(rB)\) grows. Thus with bounded \(r\) it is superlinear in \(B\) already for \(c\ge(2+\varepsilon)\log_2 B\). A reduction of all mixed thresholds to a small cover of bounded-rank integer aggregate tests cannot preserve soundness and coverage in these ranges, even for a single quartic comparison of small coefficient norm. Lean checks lifting the affine row trade through the paired bridge. [Lean](AffineTradeTranslation.lean)

The exponent comes from multiplying a total-variation error by the signed trade length. This argument leaves open summaries of row degree near \(B\), or choices of auxiliary summaries depending on raw interactions between rows. In particular the correlated pair law proves separation of certificate models. It does not yield a density lower bound for arbitrary mixed thresholds, as (2) accepts its entire support.

## Adaptive raw reads and aggregate replies

Let \(b=\lfloor n/h\rfloor\) be the number of disjoint blocks. After computing one vector aggregate, allow an arbitrary deterministic choice of at most \(q\) additional raw cells to read, with each choice permitted to depend on the aggregate and previous replies. Any accepting run on the good law has at most \(q\) unsafe block aggregates. If there were more, one unsafe block would contain none of the queried cells. Replace that block by a bad assignment with the same subtotal. The aggregate and the complete adaptive transcript agree, so soundness would fail. As the unsafe indicators are independent and have probabilities at least \(1/2\), for \(q\le b/4\) the Chernoff bound gives acceptance probability at most \(\exp(-b/16)\). For \(q=0\), the stronger bound \(2^{-b}\) above still applies.

More generally allow at most \(r\) scalar aggregate queries interleaved with at most \(q\) raw-cell queries. An aggregate query chooses new row feature functions satisfying the same degree and range bounds, based on all previous replies, and returns their exact sum. For a fixed accepting leaf, freeze the sequence of queries and concatenate its scalar feature maps into one \(r\)-coordinate vector, using zero coordinates for unused queries. The independent-block law and the value of \(h\) remain the same. Replacing an untouched block by an assignment with the same vector subtotal preserves every reply along that leaf by induction on the transcript. Hence the same \(\exp(-b/16)\) bound holds for the probability of reaching each accepting leaf if \(q\le b/4\). Each scalar reply has at most \(mW+1\) possible values, and a raw-cell query has two. The adaptive tree with the stated path budgets has at most \(2^q(mW+1)^r\) leaves by induction on the remaining budgets. Therefore the total accepting probability is at most
\[
 \min\{1,2^q(mW+1)^r\exp(-b/16)\}.
\]
This covers adaptive scalar summaries when their transcript length is small compared with the number of independent blocks. It also applies to exact replies in finite abelian groups, replacing the entropy and alphabet-size bounds by the logarithms of the available group sizes. The union bound for multiple adaptive aggregate queries differs from the single-aggregate bound, where the same test applies to every aggregate value and no union over those values is needed.

## Why the one-erasure transport pays for the trade length

The linear-in-\(L\) loss in the TV distance of a one-erasure replacement cannot in general be removed using the same per-unit mutual information. Write \(Q=2^s\) on the \(s+1\)-bit subcube. Use the same scalar feature \(F\) on every row, with \(F(0)=Q\) and \(F(x)=1\) on odd nonzero rows and \(0\) on even nonzero rows. Its odd and even sums are both \(Q\), so the top Fourier coefficient vanishes and its degree is at most \(s\). The good multiset is all \(L=2Q-1\) nonzero rows. Under this law \(F(X_i)\) is Bernoulli with \(p=Q/L\). The original aggregate \(S\) is \({\rm Bin}(n,p)\), and the one-bad-row replacement is \(Y+Q\) with \(Y\sim{\rm Bin}(n-1,p)\).

By exchangeability the posterior probability that \(F(X_i)=1\), conditional on \(S\), is \(S/n\). The rest of \(X_i\) carries no extra information about \(S\) given \(F(X_i)\). Applying the upper bound of the KL divergence by the chi-square divergence to these Bernoulli probabilities gives
\[
 I(X_i;S)=\mathbb E\!\left[D_{\rm KL}\bigl({\rm Bern}(S/n)\,\|\,{\rm Bern}(p)\bigr)\right]
 \le\mathbb E\!\left[\frac{(S/n-p)^2}{p(1-p)}\right]=\frac1n .
\]
On the other hand, at \(k_0=\lfloor(n-1)p\rfloor\) the two cumulative probabilities differ by
\[
 \Pr[S\le k_0]-\Pr[Y+Q\le k_0]
 =\sum_{j=k_0-Q+1}^{k_0-1}\Pr[Y=j]+(1-p)\Pr[Y=k_0].
\]
For \(2\le Q\le\sqrt n\) these indices lie within \(\sqrt n\) of the mean. Since \(1/2\le p\le2/3\), Stirling's estimates give each summand's binomial mass at least a constant times \(1/\sqrt n\). The TV distance is therefore \(\Omega(Q/\sqrt n)\), of order at least \(L\sqrt{I(X_i;S)}\). Squared Hellinger distance is at least half the squared TV distance, so changing the metric or the choice of a good anchor cannot improve the order of this one-erasure comparison in general. This example leaves open improvements that change the negative law rather than keeping all the other rows distributed as before.
