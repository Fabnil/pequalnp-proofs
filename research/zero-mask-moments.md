# Moment matching by zero masks and its limits for strict thresholds

Let \(Z_1,\ldots,Z_m\) indicate which rows of a Boolean table are zero. We construct a bounded-independence law for these indicators under which some row is always zero. The construction can preserve exponentially good likelihood on the negative tables relative to the independent law. It is useful for testing proofs based on exact moments of a mixed-row threshold. A separate scalar example shows why matching powers of that threshold alone does not control its strict-positive mass, even for polynomial integer ranges.

## Removing the zero count while matching prescribed moments

Let \(p\in(0,1)\), \(k\ge1\), \(m\ge k+1\), and let \(w_j=\Pr[\operatorname{Bin}(m,p)=j]\). Set \(\lambda=mp/(1-p)\). If \(\lambda\ge k+1\), the following is a probability law on \(\{1,\ldots,m\}\) matching every polynomial moment of the binomial law through degree \(k\):
\[
 w'_j=w_j-w_0(-1)^j\binom{k+1}{j}\quad(0\le j\le k+1),
 \qquad w'_j=w_j\quad(j>k+1).
\]
The correction annihilates polynomials of degree at most \(k\) by the alternating finite-difference identity, so it also preserves total mass. Its only decreases are at even \(j\). Since
\[
 \frac{w_j}{w_0\binom{k+1}j}
 =\frac{\binom mj}{\binom{k+1}j}\left(\frac p{1-p}\right)^j
 \ge\left(\frac{\lambda}{k+1}\right)^j,
\]
these decreases preserve nonnegativity. They remove the entire mass at zero. If \(\lambda\ge 2(k+1)\), then for all \(j\ge1\) one has \(w'_j\ge(3/4)w_j\). More generally the minimum relative likelihood on \(j\ge1\) is at least \(1-((k+1)/\lambda)^2\).

Draw a count from \(w'\), then choose a uniform mask of that count. For any \(a\le k\), the probability that specified \(a\) coordinates of the mask are all ones is the expected falling factorial of the count divided by \((m)_a\). It is therefore \(p^a\). Inclusion–exclusion gives the full product marginals on every \(k\)-set. This yields an exchangeable \(k\)-wise independent Bernoulli\((p)\) mask that always has a one.

Lean verifies the alternating binomial sum and the exact preservation of lower binomial moments by the signed correction. [Lean](ZeroMaskMomentTrade.lean) · [Axiom audit](zero-mask-moment-audit.log)

For \(Q=2^{B-1}\), take \(p=1/Q\) and use these indicators as the zero masks of \(B\)-bit rows. In each unmarked coordinate choose a uniform nonzero even row, independently given the mask. Each set of at most \(k\) rows is now independent uniform even. A real multilinear monomial of total degree at most \(d=B-1\), with \(k\ge d\), touches at most \(k\) rows and misses a raw column in every row that it touches. Its mean agrees with that on independent uniform odd rows by flipping a missed coordinate to exchange the parity classes. This gives exact degree-\(d\) moment matching from the all-odd product law to a law supported on tables with an empty row. The earlier histogram swap already rules out a sound threshold accepting every all-odd table by row symmetrization. Here the negative law has the additional row-marginal and likelihood statements.

Instead take \(p=2^{-B}\) and use uniform nonzero rows of both parities on unmarked coordinates. Each set of \(k\) rows is then independent uniform on the full row cube, so every monomial depending on at most \(k\) distinct rows retains its expectation. Conditional on the zero mask, the raw table has exactly the same distribution as under full independent uniform bits. Thus the pointwise likelihood bound on \(w'\) holds at every raw table with an empty row as well.

## Near-optimal likelihood at orders below the mean

Write \(\mu=mp\), assume \(p\le1/2\) and \(\mu\) is sufficiently large, and take \(1\le k\le\mu/10\). Put \(a_i=\lfloor\mu\rfloor+i\) for \(0\le i\le k\). Let \(c_i\) be the Lagrange weights for evaluation at zero on these nodes, so \(f(0)=\sum_i c_i f(a_i)\) for every polynomial of degree at most \(k\). Remove \(w_0\) at zero and add \(w_0c_i\) at node \(a_i\). This is an exact moment correction. Its relative magnitudes at the correction nodes satisfy
\[
 \frac{w_0|c_i|}{w_{a_i}}\ \le\
 C(\sqrt\mu+1)w_0\exp(Ck(k+1)/\mu)
 \left(\frac{2e(\mu+k)}{k}\right)^k .
 \tag{1}
\]
Indeed \(|c_i|\le (\mu+k)^k/(i!(k-i)!)\) by the interpolation formula, and \(\binom ki\le2^k\), \(k!\ge(k/e)^k\). The binomial mode lies at \(\lfloor\mu\rfloor\) or one above it. Chebyshev's inequality puts at least \(3/4\) of the mass within \(2\sqrt\mu\) of the mean, so the mode has mass \(\Omega(1/(\sqrt\mu+1))\). If the mode is one above \(\lfloor\mu\rfloor\), the adjacent ratio is at most \((\mu+1)/\mu\). In the corrections' interval the adjacent ratios are at least \((\mu-k-1)/(\mu+k+2)\) since \(p/(1-p)\le1\). Multiplying at most \(k\) adjacent ratios gives the lower estimate for \(w_{a_i}\) used in (1).

If \(k=o(\mu)\), the right-hand side of (1) is \(w_0e^{o(\mu)}\), so it is eventually below one. Hence the corrected law is nonnegative and has minimum likelihood at least \(1-w_0e^{o(\mu)}\) relative to \(w\) on positive counts. A sufficiently small absolute constant bound \(k\le c\mu\) still makes the likelihood loss \(e^{-\Omega(\mu)}\).

This exponent is near-optimal when \(k=o(\mu)\). For any law supported on positive counts matching the first moment, suppose \(w'_j\ge (1-\varepsilon)w_j\) for \(j\ge1\). The residual nonnegative measure has mass \(w_0+\varepsilon(1-w_0)\) and first moment \(\varepsilon\mu\). Every position in its support is at least one. Thus \(\varepsilon\ge w_0/(\mu-1+w_0)\) when the denominator is positive.

## A necessary moment order

The order of achievable moment matching above is a constant fraction of the largest possible when \(p\le1/2\). In fact for large \(\mu=mp\), any law on positive counts matching the binomial law through degree \(k\) has
\[
 k\le 2\mu+O(\sqrt{\mu\log(\mu+2)}).
 \tag{2}
\]
An elementary bound \(k=O(\lambda+1)\) holds with no lower bound on \(\mu\). Choose \(h\ge 8e\lambda+3\) and use the degree-\((2h+1)\) test \((1-z)\prod_{j=1}^h(1-z/j)^2\). It is positive at zero and nonpositive on all positive integers. Its negative contribution to the binomial expectation, divided by \(w_0\), is at most \(\sum_{j>h}j(4e\lambda/j)^j\), using \(\binom{j-1}{h}^2\le4^j\) and \(w_j/w_0\le \lambda^j/j!\). This sum is below one. A law supported on positive counts cannot match the expectation of this test. The bound is automatic if the test degree exceeds \(m\).

For (2), under the independent Bernoulli law write \(Y_i=(Z_i-p)/\sqrt{p(1-p)}\), \(Z=\sum_i Z_i\), and \(B_j(Z)=\sum_{|I|=j}\prod_{i\in I}Y_i\). The symmetric \(B_j\) have degree \(j\) in \(Z\), are orthogonal, and have squared norms \(\binom mj\). These facts follow by centering and independence. Put \(\gamma=\sqrt{p/(1-p)}\) and
\[
 K_r=\sum_{j=0}^r \binom mj\gamma^{2j},\qquad
 F_r(Z)=\frac{1}{K_r}\sum_{j=0}^r(-\gamma)^j B_j(Z).
\]
Since \(B_j(0)=\binom mj(-\gamma)^j\), one has \(F_r(0)=1\) and \(\mathbb E[F_r(Z)g(Z)]=g(0)/K_r\) for every polynomial \(g\) of degree at most \(r\), by expansion in the orthogonal basis. In particular \(\mathbb E F_r^2=1/K_r\).

In \(Z B_r\) the coefficient on \(B_{r+1}\) is \(\sqrt{p(1-p)}(r+1)\). In the product of \(B_r\) and \(\sum_i Y_i\), each distinct set of size \(r+1\) occurs \(r+1\) times. Repeated positions contribute lower degrees since a square of a two-valued coordinate is affine in that coordinate. Thus the projection of \(Z F_r\) onto degrees at most \(r\), evaluated at zero, is the negative of this top term at zero; the full product vanishes there. Applying the reproducing identity gives
\[
 \frac{\mathbb E[Z F_r(Z)^2]}{\mathbb E[F_r(Z)^2]}
 =p(m-r)\frac{\Pr[\operatorname{Bin}(m,p)=r]}{\Pr[\operatorname{Bin}(m,p)\le r]}.
\]
If \(k\ge2r+1\), the ratio would be at least one under the matched law supported on positive counts. For \(r=\lceil\mu+C\sqrt{\mu\log(\mu+2)}\rceil\) and a sufficiently large absolute \(C\), the binomial upper tail at \(r\) is below \(1/(4\mu)\), while \(r<m\) for large \(\mu\) and \(p\le1/2\). The displayed ratio is then below one, proving (2).

The same moment identity explains a limit of nonnegative mask filters. For any polynomial \(q\) with degree at most \(k-1\), \(q(0)=1\), and \(q(j)\ge0\) at every positive integer count, one must have \(\mathbb E[(Z-1)q(Z)]\ge0\). Consequently
\[
 \mathbb E[q(Z)\mathbf1[Z\ge1]]\ \ge\ w_0/(m-1) \qquad (m>1).
\]
Such a filter can suppress the negative contribution relative to the zero-free mass by at most a polynomial factor within the available moment budget.

## Scalar moments can conceal a positive atom at polynomial range

Fix integers \(k,M\ge1\) and nodes \(x_j=-Mj^2\), \(0\le j\le k\). Take the Lagrange weights \(c_j\) for evaluation at \(1\) on these nodes. For \(\delta=1/M\), direct factoring gives
\[
 c_0\le e^{2\delta},\qquad
 |c_j|\le\frac{\delta e^{2\delta}}{j^2}\prod_{\substack{1\le l\le k\\l\ne j}}\frac{l^2}{|l^2-j^2|}
 =\frac{\delta e^{2\delta}}{j^2}\frac{2(k!)^2}{(k-j)!(k+j)!}
 \le\frac{2\delta e^{2\delta}}{j^2}\quad(j\ge1).
\]
Here \(\prod_{l=1}^k(1+\delta/l^2)\le e^{2\delta}\) by the sum of reciprocal squares. With \(C_+=\sum_{c_j>0}c_j\) and \(\alpha=1/C_+\), set
\[
 \nu_+=\alpha\delta_1+\alpha\sum_{c_j<0}|c_j|\delta_{x_j},
 \qquad
 \nu_-=\alpha\sum_{c_j>0}c_j\delta_{x_j}.
\]
The weights sum to one on both sides since \(\sum_j c_j=1\). These laws have identical polynomial moments through degree \(k\). The second law has no positive values, while the first gives mass
\[
 \nu_+(\mathbb Z_{>0})=\alpha\ge\frac{2}{1+e^{2/M}(1+4/M)}=1-O(1/M)
\]
to the positive atom. Both integer ranges lie in \([-Mk^2,1]\). For example, a fixed \(M\) gives a constant positive mass even with matching all moments up to \(k\), at score range polynomial in \(k\). Taking larger \(M\) makes that mass tend to one.

This is a counterexample to an inference from scalar moments alone. Realizing the two laws by evaluations of one raw-table polynomial is a separate question. In the raw-table problem, the higher moments enabled by the zero-mask law apply to powers of the score under the full cube law, with the factor \(w_0\) lost on passing to the positive conditional law. Matching the all-odd law has the additional restriction that a powered monomial must still omit some bit in every row. The likelihood, upper moment order, and scalar range estimates are written proofs.
