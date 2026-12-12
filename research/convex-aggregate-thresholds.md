# Density limits for convex aggregate interactions

Let a table have \(m\) rows of \(B\) Boolean bits. A real threshold score is sound if it is nonpositive whenever some row is zero. Fix \(2\le c\le B\), take a uniform sufficiently large \(B\), and put
\[
 \delta_{B,c}=2^{-(B+1)}
 \left\lfloor\frac{(c-1)\log B}{16\log(2+(c-1)\log B)}\right\rfloor.
\]
Use the common product law \(\mu=\rho^{\otimes m}\) from the [truncated row-additive bound](row-additive-threshold-truncation.md), the equal mixture on each row of the uniform nonzero law and the uniform nonzero law with weight deviation above \(\sqrt{B\log B}\). Under this law a sound row-additive threshold with row degree at most \(B-c\) accepts with probability at most
\[
 A=\min\{1,\exp(1-(1-e^{-1})m\delta_{B,c})\}.
\]

Consider a possibly dense mixed-row score
\[
 p(X)=a_0+\sum_i a_i(X_i)+\Phi(Z(X)),\qquad
 Z(X)=\sum_i b_i(X_i)\in\mathbb R^r,
\]
where each scalar row score \(a_i\) and coordinate of each row summary \(b_i\) has degree at most \(B-c\). Assume \(\Phi\) is finite convex on \(\mathbb R^r\). It suffices that it has a supporting affine minorant on the aggregate image at each reachable aggregate. The interaction can use every pair of rows. If \(p\) is sound, its accepted mass is bounded by
\[
 \Pr_\mu[p>0]\ \le\ \sum_z \min\{\Pr_\mu[Z=z], A\}.
 \tag{1}
\]
For integer aggregates in \([-W,W]^r\), the bound is at most \((2W+1)^r A\). Thus a family of these scores with \(r\log(2W+1)=o(m\delta_{B,c})\) retains the row-additive density exponent. In particular this limits positive semidefinite interactions on a small number of bounded integer row summaries. Slopes and additive coefficients can be arbitrary reals.

For each reachable \(z\), choose a supporting slope \(g_z\). The affine replacement
\[
 p_z(X)=a_0+\sum_i a_i(X_i)+\Phi(z)+g_z\cdot(Z(X)-z)
\]
is row-additive with degree at most \(B-c\) per row. It is sound because \(p_z(X)\le p(X)\) for every table. On the fiber \(Z=z\) it has the same value as \(p\). The accepted mass on that fiber is therefore at most \(A\), and is also at most the fiber mass. Summing proves (1). For any \(0<\lambda<1\), the same proof bounds the total by \(A^{1-\lambda}\sum_z\Pr_\mu[Z=z]^\lambda\), useful when the aggregate has low Rényi entropy rather than small range.

## The profiles responsible for any concave-interaction gain

There is a geometric variant for arbitrary \(\Phi\), including concave interactions. Write \(a(X)=a_0+\sum_i a_i(X_i)\), and let
\[
 K=\operatorname{conv}\{(Z(Y),a(Y)): Y\text{ contains a zero row}\}
      +\bigl(\{0\}^r\times(-\infty,0]\bigr).
\]
An accepted profile outside \(K\) can be covered by a sound row-additive score. In fact, (1) bounds the mass of all accepted profiles outside \(K\), even though \(\Phi\) is arbitrary. For each fiber \(Z=z\) containing an accepted profile outside \(K\), choose one with the least additive value. Strict separation of that point from the closed convex set \(K\) gives a separating affine function in \((z,a)\). Its coefficient on \(a\) is nonnegative because \(K\) extends downwards. Evaluating it on tables gives a sound row-additive score. It accepts the chosen profile and all other such accepted profiles in that fiber, by the minimum and the nonnegative coefficient. Sum the bounds over fibers as before.

Consequently a low-summary-rank concave interaction that substantially improves the density must accept good profiles lying in the downward convex hull of bad profiles. This locates the required discrete obstruction: the actual bad tables in an aggregate fiber must leave space that convex combinations of bad profiles fill. The claim concerns one sound strict comparison. A conjunction of individually unsound comparisons can exploit equality and has no such tangent bound. The new statements are proved in text.
