# Cost of a single exact row-additive comparison with a fractional read cap

Fix \(0<\delta<1/2\). For square \(m\times m\) raw tables, suppose one strict comparison
\[
 C+\sum_{i=1}^m f_i(X_i)>0
\]
decides the no-empty-row predicate exactly. Each \(f_i\) is a sum of signed integer terms of magnitude at most one, each evaluable with at most \(d=\lfloor\delta m\rfloor\) adaptive raw reads confined to row \(i\). Then the number of terms is at least
\[
 m^{(1-\delta)/\delta-o(1)}.
\tag{1}
\]
For fixed \(\delta\) and large \(m\) this is an exponent of order \(1/\delta\), as in the single-comparison upper construction. It concerns one exact row-additive comparison. A catalog of sound partial comparisons does not directly supply the uniform row approximation used below.

## A signed witness for sampling without replacement

Use row width \(B=m\), retention \(p=d/B\), and \(r=(1-p)/p\). The following witness is available for \(\eta=\Theta(1/m)\). There is a real signed measure \(\mu\) on the weights \(0,\ldots,B\) with \(\mu_0=\eta\), \(\|\mu\|_1\le1\), whose induced signed measure of the number of ones seen in a uniformly sampled \(d\)-set has norm
\[
 O_\delta\bigl(\eta^r\log^r(1/\eta)\bigr).
\tag{2}
\]

First construct the analytic witness used in the lossy population recovery argument. Write \(s=1/\ln(1/\eta)\), \(a=1-s\), \(\beta=\eta/s\), and
\[
 F(z)=s\exp\left(\ln(\beta)\frac{1+az}{1-az}\right).
\]
Its constant coefficient is \(\eta\); its coefficient at degree \(j\) has magnitude at most \(s a^j\) by Cauchy's coefficient bound on the unscaled unit disk. Evaluate \(F\) at \(1-p+p z\) for \(|z|\le 1+s\). The image of the inner argument \(a(1-p+p z)\) is a disk inside the unit disk with leftmost real coordinate \(a(1-2p-ps)\). The right-half-plane transform \((1+u)/(1-u)\) maps this disk to a disk, has its minimum real part at the image of that leftmost point, and this minimum is \(r-O_\delta(s)\). It follows that
\[
 \max_{|z|\le1+s}|F(1-p+p z)|\le O_\delta(\eta^r\ln^{r-1}(1/\eta)).
\]
Here \(a(1+ps)<1\), so the transformed disk stays away from the pole for large \(m\). Truncate \(F\) at degree \(K=\lceil C_\delta\ln^2(1/\eta)\rceil\). The tail is at most \(\sum_{j>K}s[a(1+ps)]^j=O_\delta(\eta^{r+2})\) there for a sufficiently large constant. Let \(F_K(z)=\sum_w\mu_w z^w\) be the truncated polynomial and \(G(z)=F_K(1-p+pz)\). Its coefficients describe binomial thinning. The signed coefficients \(\mu\) still have norm at most one and \(\mu_0=\eta\). [Population recovery construction, Proposition 9](https://proceedings.mlr.press/v65/polyanskiy17a/polyanskiy17a.pdf#page=13)

The key transfer is from thinning to a fixed-size mask. On the basis \((z-1)^j\), the generating polynomial \(H\) of the hypergeometric output from \(\mu\) is obtained by multiplying the coefficient of \(G\) by
\[
 \lambda_j=\frac{(d)_{\underline j}}{(B)_{\underline j}p^j}.
\]
Indeed, for a fixed row of weight \(w\), each \(j\)-subset of its ones lies in the sampled set with probability \((d)_{\underline j}/(B)_{\underline j}\); expanding \(z^J=(1+(z-1))^J\) yields this rule. Newton differences at zero express the multiplier on degree at most \(K\) exactly:
\[
 H(z)=\sum_{t=0}^K \frac{(\Delta^t\lambda)_0}{t!}\,(z-1)^tG^{(t)}(z).
\tag{3}
\]

Here \(\lambda_{j+1}=(1-rj/(B-j))\lambda_j\) and \(0\le\lambda_j\le1\) for \(j\le K\). Set \(q=C/\sqrt B\) with \(C\) large depending only on \(\delta\). For \(j+t\le K\), the discrete Leibniz rule gives
\[
 |(\Delta^t\lambda)_j|\le t!q^t .
\tag{4}
\]
For detail, write \(u(j)=j/(B-j)\). For \(j+v\le K\) one has \(|u(j)|\le2K/B\) and \(|\Delta^v u(j)|/v!\le2(2/B)^v\) for \(v\ge1\), by taking differences of \(B/(B-j)\). In the induction step use \(\Delta\lambda=-r u\lambda\), the Leibniz rule and the induction bound at all shifted indices. After division by \(t!q^{t-1}\) the upper bound is at most
\[
 (r/t)\left[2K/B+2\sum_{v=1}^{t-1}(2/(Bq))^v\right]\le q .
\]
This holds because \(K=o(\sqrt B)\) and \(C\) can dominate an absolute constant times \(\sqrt r\). This proves (4).

On \(|z|\le1+s/2\), Cauchy bounds \(|G^{(t)}(z)|\le t!(2/s)^t\|G\|_{\infty,1+s}\). Substitute (4) in (3) and use \(|z-1|\le3\); the resulting factor is bounded by \(\sum_{t=0}^K(6Kq/s)^t\le2\) since \(Kq/s=o(1)\). Taking the coefficient norm from the slightly enlarged disk via the geometric series adds \(O(1/s)\), proving (2). This estimates the actual sampling-without-replacement operator. A generic total-variation comparison with binomial thinning would give an error of order \(K^2/B\), much larger than the small bound in (2).

## Single exact comparison forces many uniformly accurate row scores

For row \(i\) let \(l_i,u_i\) be the minimum and maximum of \(f_i\) on nonzero rows, put \(D_i=u_i-l_i\), and set \(D=\sum_i D_i\). Exactness gives \(C+\sum_i l_i>0\). Compare against the input where row \(i\) is zero and all other row scores are maximal to obtain
\[
 b_i=l_i-f_i(0)>D-D_i .
\]
This is a positive integer. At least half the rows have \(D_i\le2D/m\). On each of them define \(g_i=(l_i-f_i)/b_i\), so \(g_i(0)=1\) and \(|g_i(x)|\le2/(m-2)\) on nonzero rows.

If \(f_i\) has \(M_i\) terms, then \(|l_i|\le M_i\), so \(g_i\) is a linear combination of bounded depth-\(d\) row functions with coefficient norm at most \(2M_i\). On exchangeable rows of fixed weight \(w\), even adaptive queries have the response law of successive draws without replacement. Prune repeated queries, then pad to \(d\) distinct queries ignoring the extra answers. Conditional on the total number \(J\) of sampled ones, the answer sequence is uniform among strings of that weight independently of \(w\). Thus the symmetric average of each term is the expected value of a function of \(J\) bounded in magnitude by one. Apply the witness (2) with \(\eta=4/(m-2)\). Its pairing with the symmetric average of \(g_i\) is at least \(\eta-2/(m-2)=\eta/2\), while its magnitude is at most \(2M_i\|H\|_A\). Hence \(M_i=\Omega_\delta(\eta^{1-r}/\log^r(1/\eta))\). Summing over the at least \(m/2\) such rows and noting \(r=(1-\delta)/\delta+o(1)\) proves (1).
