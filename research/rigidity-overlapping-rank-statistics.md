# Joint rank statistics on overlapping local blocks

Fix \(J,C\) independent of \(n\). Choose \(J\) rectangles before the data and public factors are sampled. Their side lengths lie in \([r/3,Cr]\). They may overlap. Use balanced public factors \(U,V\) sampled independently and uniformly as in the [two-sided compression model](rigidity-compression-code.md). For each block, project away its two restricted public factors and observe the rank of the resulting matrix. The tester sees the full public factors and the \(J\) ranks.

If \(\tau=\eta r\to\infty\), the total variation distance from the uniform-input law tends to zero. More precisely it is
\[
e^{-\Omega(r)} + e^{-\Omega(\tau^2)},
\]
with constants depending on \(J,C\). This holds for independent Bernoulli errors of rate \(\eta\le1/2\). It also holds for the parity sum of an even number \(L\le n^2/2\) of independent uniform cell flips, using \(\eta=L/n^2\). In the latter model one can take \(L=2\lfloor D/2\rfloor\) to ensure the rigidity error budget for every outcome.

## Joint Gaussian moments

Take the union of the chosen row indices and the union of their column indices. Their respective sizes lie in \([r/3,JCr]\). Except with probability \(e^{-\Omega(r)}\) over the public factors, both check spaces on these unions have the following properties. Every nonzero word has weight at least \(d=\lfloor\delta r\rfloor\), and every word is at distance at least \(d\) from the all-one vector. Here \(\delta>0\) is sufficiently small depending on \(J,C\). To prove this, union-bound the binary balls at zero and at one. For every fixed nonzero word, membership in the check space has probability \(2^{-a}\) or \(2^{-b}\) respectively. The ball at one omits the zero word because the length is at least \(r/3\). Each ball has at most \(2^{r/8}\) words for a small fixed \(\delta\).

For each projected block let \(p_j\le q_j\) be its sorted dimensions, and let \(\nu_j=p_j-\operatorname{rank}\) be its nullity on the smaller side. For fixed public checks consider a product moment
\[
M_{\mathbf i}=\mathbb E\prod_{j=1}^{J}{\nu_j\brack i_j}_2 ,
\]
with \(M_{\mathbf i}^0\) the uniform-input moment. Each term in the product counts choices of \(i_j\)-dimensional kernel subspaces. A simultaneous choice imposes linear parity constraints on the union rectangle, even if its blocks overlap. Let \(F\) be the span of all the mask spaces of those constraints. Its dimension is at most \(\sum_j i_j q_j\), with \(q_j\le Cr\). The probability that all constraints hold is the mean of the Fourier coefficients over \(F\). Uniform input gives exactly \(2^{-\dim F}\).

Every mask in \(F\) has its columns in the left union check space and its rows in the right union check space. Extension of a local check by zero inside the union preserves its annihilation property. Hence each nonzero mask has weight at least \(d^2\). For the even-flip law we also need its distance from the full all-one mask to be at least \(d^2\). Every column within the union has at least \(d\) zeros there, by the good distance from one. There are at least \(r/3\ge d\) such columns. Thus both noise laws have nonnegative Fourier coefficients at nonzero masks bounded by \(\exp(-2\eta d^2)\). For the flip law this follows from \((1-2w/n^2)^L\le\exp(-2\eta\min(w,n^2-w))\), using the even parity of \(L\).

Choose \(K=\lfloor c\tau\rfloor\) for a sufficiently small constant \(c>0\). For every \(i_j\le K\) and good public input, the sum over nonzero masks in \(F\) is at most \(\zeta=\exp(-\Omega(\eta r^2))\), by \(\dim F\le CJrK\). Multiplying the uniform kernel probability by a factor in \([1,1+\zeta]\) bounds its planted counterpart. Summing over the kernel subspaces gives
\[
0\le M_{\mathbf i}-M_{\mathbf i}^0\le\zeta M_{\mathbf i}^0.
\tag{1}
\]
In particular, the single-block moments through \(K\) are at most \(8\cdot2^{-v^2}\) at index \(v\). By Markov and the Gaussian binomial lower bound \({m\brack K}_2\ge2^{K(m-K)}\) for \(m\ge K\), under either law the maximum nullity \(W=\max_j\nu_j\) satisfies
\[
\Pr[W\ge u]\le 8J
\begin{cases}
2^{-u^2} & u\le K,\\
2^{-Ku} & u>K.
\end{cases}
\tag{2}
\]
Terms whose requested dimension exceeds their smaller side are zero in the union bound.

## Staggered truncations for correlated nullities

The [one-variable Gaussian inversion](rigidity-noise-rank-statistics.md) gives a polynomial \(T_s^{(k)}(v)\) in Gaussian counts of indices at most \(k\). It equals \([v=s]\) for \(v\le k\) and, for \(v>k\), obeys
\[
|T_s^{(k)}(v)|
\le 2^{\binom{k-s+1}{2}}{k\brack s}_2{v\brack k}_2
\le16\cdot2^{kv-(k^2-k)/2}.
\tag{3}
\]
In its expansion the coefficient of \({v\brack i}_2\) has magnitude at most \(4\cdot 2^{i^2/2}\). Clipping to the same degree in all coordinates would require controlling a high product when several overlapping blocks have the same rare large nullity. Instead put \(k_*=\lfloor K/8^J\rfloor\) and \(k_j=8^{j-1}k_*\). For large \(\tau\), all these are positive. Their sum is at most \(K/7\), and \(\sum_{\ell<j} k_\ell\le k_j/7\).

Fix a value pattern \(s_j\le k_j\). Replace its indicators by \(T_{s_j}^{(k_j)}\) in increasing order of \(j\). The \(j\)-th error vanishes unless \(W>k_j\). On \(W=w>k_j\), (3) bounds the magnitude of the error integrand by
\[
16^J\,2^{(k_j+\sum_{\ell<j}k_\ell)w-(k_j^2-k_j)/2}.
\]
The later indicator factors are bounded by one. For \(w\le K\) the first line of (2) makes this summable with error \(O_J(2^{-\Omega(k_j^2)})\). The exponent after combining the tail and integrand is at most \(-w^2+(8/7)k_j w-(k_j^2-k_j)/2\), decreasing on \(w\ge k_j\) and already \(-\Omega(k_j^2)\) at \(w=k_j\). For \(w>K\) the second line of (2) makes the error \(O_J(2^{-\Omega(K^2)})\). Consequently the expectation of the product of the truncated tests differs from the point probability by \(\exp(-\Omega(k_*^2))\) under either law.

Expanding the product uses (1), with all total indices at most \(K/7\). The sum of coefficient magnitudes is at most \(4^J(K+1)^J2^{K^2/98}\). The uniform mixed moments of these indices are at most \(2^{O_J(K^2)}\), by \(\prod_j{\nu_j\brack i_j}_2\le4^J 2^{(K/7)W}\) and (2). Decrease \(c\) if necessary so \(\zeta\,2^{O_J(K^2)}=\exp(-\Omega(\eta r^2))\). This is possible since \(\eta\le1/2\). Therefore the point probabilities match to error \(\exp(-\Omega(k_*^2))\) on every retained pattern. There are only \((K+1)^J\) such patterns. The probability that any coordinate lies above its cutoff is itself \(\exp(-\Omega(k_*^2))\), by (2) and a union bound. Summing over patterns and averaging the rare bad public check spaces proves the assertion.

The finite inversion identity is [Lean checked](TruncatedGaussianMobius.lean). The mixed-moment and staggered truncation estimates are written proofs. The result allows overlap for a fixed number of local blocks. Families growing polynomially with \(n\) and input-dependent block choices require further arguments.

For Bernoulli noise, a fixed polynomial-size family can also be partitioned into groups of at most \(J\) blocks, provided the cell sets of different groups are disjoint. Conditional on the public factors, the group observations are then independent under both laws. The group bounds add in total variation. For \(r\gg\log n\) and \(\eta r\gg\sqrt{\log n}\), the sum is \(o(1)\).
