# Row-mask moment matching cannot uniformly suppress negative tables at the linear scale

Consider $m$ rows of $B$ raw bits. A table is negative if some row is zero. The row width of a raw multilinear polynomial is the largest number of distinct rows used by a monomial of nonzero coefficient. Here the claimed obstruction concerns a polynomial filter uniformly small on negative inputs and large on at least one table. Its coefficients and its degrees within rows are unrestricted.

## Exact reduction to extrapolation at one integer point

Let $m\ge2$, let $0\le h<m$, and suppose a real polynomial $R$ of row width at most $h$ satisfies $R(X)\ge1$ at some table $X$ and $|R(Y)|\le\varepsilon$ at every negative table. Then for an absolute constant $C$,

$$
\log(1/\varepsilon)\ \le\ C h^2/(m-1)+ 2h/\sqrt{m-1}.
\tag{1}
$$

For a row set $S$, let $X_S$ retain its rows in $S$ and zero all other rows. For each integer $j=0,\ldots,m$, average $R(X_S)$ over uniform $j$-subsets $S$. A raw monomial using row set $I$ takes the value of the monomial at $X$ times $[I\subseteq S]$. Its average is its value at $X$ times

$$
\frac{\binom{j}{|I|}}{\binom{m}{|I|}}
=\frac{(j)_{|I|}}{(m)_{|I|}},
$$

including zero when $j<|I|$. Thus the averages agree with a real univariate polynomial $G(j)$ of degree at most $h$. One has $|G(j)|\le\varepsilon$ at every integer $0\le j<m$, and $G(m)=R(X)\ge1$.

Lean checks the finite average formula and the existence of this degree-bounded univariate polynomial for every finite signed row-monomial sum. [Lean](MaskAveraging.lean) · [Axiom audit](mask-averaging-audit.log)

If $\varepsilon=0$, the $m$ roots already contradict $h<m$. For $\varepsilon>0$ and $h\ge1$, the Coppersmith–Rivlin discrete growth inequality gives
$\sup_{[0,m-1]} |G|\le \varepsilon\exp(C h^2/(m-1))$. Rescale to $[-1,1]$ and apply the Chebyshev extremal inequality at $1+2/(m-1)$. Since $T_h(1+v)=\cosh(h\operatorname{arcosh}(1+v))$ and $\operatorname{arcosh}(1+v)\le\sqrt{2v}$, the extrapolation costs a factor at most $\exp(2h/\sqrt{m-1})$. Combining with $G(m)\ge1$ proves (1). The case $h=0$ follows from constancy. [Coppersmith and Rivlin](https://doi.org/10.1137/0523054) · [Precise discrete bound, Theorem 2.2](https://academic.oup.com/imajna/article/39/3/1360/5001154)

The exponential scale $h^2/m$ is attainable in this uniform-separation problem when $h$ exceeds a sufficiently large multiple of $\sqrt m$ and $h<m$. Use a small-error approximating polynomial for $\operatorname{AND}_m$ on one designated bit from each row. A negative table forces that AND to zero, and the table with all designated bits one attains value one. Normalize at that table and square the approximation if a nonnegative filter is required. The small-error approximate degree bound $O(\sqrt{m\log(1/\varepsilon)})$ still has the same order after squaring; choosing the constants yields uniform negative error $\exp(-\Omega(h^2/m))$. This statement concerns separation from one positive table, so it does not assert that this filter represents an arbitrary certificate. [de Wolf, small-error approximate degree](https://arxiv.org/abs/0802.1816)

## Consequence for the zero-mask moment method

Under uniform independent raw bits the zero-row count is $\operatorname{Bin}(m,p)$, $p=2^{-B}$. A moment-matched zero-mask law supported on positive zero counts has available order $k=O(mp+1)$ for $p\le1/2$. The elementary upper bound is obtained by testing equality of expectations of a polynomial positive at zero and nonpositive at the positive integer counts, as in the preceding zero-mask result. Giving the other rows independent uniform nonzero values lifts this moment matching to every raw polynomial of row width at most $k$.

Consequently, if the argument uses this width guarantee, and extracts a density bound from a filter that is nonnegative on the positive tables, at least one on the accepted tables, and uniformly bounded in absolute value by $\varepsilon$ on negative tables, then (1) caps the uniform suppression exponent at

$$
O\bigl(k^2/m+k/\sqrt m\bigr)=O\bigl(m/4^B+\sqrt m/2^B+1\bigr).
$$

In particular this path cannot obtain uniform error $\exp(-\Omega(m/2^B))$ in the regime $B\to\infty$ with $m/2^B\to\infty$. The obstruction applies even if the filter is constructed from the full signed score and all its actual negative values. It leaves open filters that control a signed or distribution-weighted expectation on negative tables, rather than a uniform error.

## Total-variation control for an interpolation correction

There is a direct correction of normalized variation $O(1)$ through order $\Theta(\sqrt{\mu})$, where $\mu=mp$ grows and $p\le1/2$. Let $w_j$ denote the binomial count probabilities, $\lambda=mp/(1-p)$ and $k\ge1$ satisfy $1+k^2\le \min(m,\lambda/4)$. Set $a_j=1+j^2$ for $0\le j\le k$, and let $c_j$ be the Lagrange weight for evaluation at zero at these nodes. Remove the mass $w_0$ at zero and add $w_0c_j$ at node $a_j$. The correction preserves all moments through $k$.

In absolute value,

$$
 |c_0|=\prod_{l=1}^k(1+l^{-2})\le e^2,\qquad
 |c_j|\le
 \frac{e^2}{j^2}
 \prod_{\substack{1\le l\le k\\ l\ne j}}\frac{l^2}{|l^2-j^2|}
 =
 \frac{2e^2(k!)^2}{j^2(k-j)!(k+j)!}
 \le\frac{2e^2}{j^2}\quad(j\ge1).
$$

The sign of $c_j$ is $(-1)^j$. The binomial ratio satisfies $w_a/w_0\ge(\lambda/a)^a$, because $\binom ma\ge (m/a)^a$. At every potentially negative correction node, $a_j\ge2$ and the ratio is at least $4^{a_j}\ge16>2e^2\ge |c_j|$. Hence no correction node has negative mass. The sum of the absolute corrections divided by $w_0$ is at most $1+5e^2$.

Let $\mu_j$ denote the raw law conditional on exactly $j$ empty rows. For any polynomial $R$ of row width at most $k$, the exact identity is

$$
\mathbb E_{\mu_0}R=\sum_{j=0}^k c_j\,\mathbb E_{\mu_{a_j}}R.
$$

The equality also holds for a fixed nonempty anchor table when $\mu_{a_j}$ is replaced by uniform erasure of $a_j$ of its rows and $\mu_0$ by the anchor. This is the same polynomial-in-count interpolation used above. Thus the conditioning factor $w_0$ can cancel exactly in a total-variation argument. At this order even the stronger requirement that $R$ be uniformly small only on the correction layers costs a constant error, by the same identity at any anchor with $R\ge1$.
