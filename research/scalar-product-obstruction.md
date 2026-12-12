# A through-product obstruction to scalar moment matching

A moment argument for signed row interactions needs information beyond local moments of a scalar row feature. The example below uses the same quadratic score on every mixture of valid and invalid row laws. Its acceptance under the valid product law can be inverse polynomial even when all scalar monomials of degree up to $k$ have the same expectations on every invalid product law.

There is a separate Boolean-row obstruction to realizing the particular residue mechanism in the example. It uses the unique multilinear polynomial on the cube over a residue ring, as in [On the Degree of Boolean Functions as Polynomials over \(\mathbb Z_m\), Fact 1](https://arxiv.org/abs/1910.12458).

## Scalar alphabets

Fix $m,k\ge1$, let $r=2\lceil k/2\rceil$, and choose an integer

$$
q\ \ge\ \max\{m+1,\, 2e(2e)^r\}.
$$

There are disjoint valid and invalid alphabets within the integers, with the following properties.

1. The two row laws match scalar moments of orders $0,\ldots,r$.
2. The quadratic score $P(Y)=1-(\sum_iY_i)^2$ is never positive if any $Y_i$ is an invalid symbol.
3. Under $m$ independent valid symbols its acceptance probability is exactly $2^{-rm}\binom{rm}{rm/2}=\Theta((rm)^{-1/2})$.

Write $p_j=2^{-r}\binom rj$ for $0\le j\le r$. The valid symbol $q(j-r/2)$ occurs with probability $p_j$. The invalid alphabet is the translate by one. For $\epsilon=1/q$, let

$$
L_j(t)=\prod_{\ell\ne j}\frac{t-\ell}{j-\ell},\qquad
w_j=\sum_{a=0}^r p_a L_j(a-\epsilon).
$$

For every polynomial $H$ of degree at most $r$, Lagrange interpolation applied to $H(t+\epsilon)$ gives

$$
\sum_j w_j H(j+\epsilon)=\sum_a p_a H(a).
$$

In particular the weights sum to one, and the change of variable $Y=q(t-r/2)$ gives the asserted scalar moments. To check positivity, when $t\in[-1,r]$ each factor $|t-\ell|$ is at most $r+1$. The product rule gives

$$
|L_j'(t)|\le \frac{r(r+1)^{r-1}}{j!(r-j)!}
\le e(2e)^r p_j.
$$

The last inequality follows from $r!\ge(r/e)^r$ and $(1+1/r)^{r-1}\le e$. At $\epsilon=0$ the weight is $p_j$, so the mean value bound and the choice of $q$ imply $w_j\ge p_j/2$. All weights are rational.

Since valid symbols are $0$ modulo $q$ and invalid symbols are $1$ modulo $q$, a table with $t$ invalid symbols has sum congruent to $t$. If $1\le t\le m<q$, that sum cannot be zero. On valid tables, the sum divided by $q$ has distribution $\operatorname{Bin}(rm,1/2)-rm/2$, giving the exact acceptance probability. For $k=O(\log m)$, $q$, the symbol magnitudes and the maximum score magnitude are polynomial in $m$. The score has integer coefficients and scalar degree two.

For any fixed invalid mask and independent symbols conditioned on that mask, the expectation of each scalar monomial of total degree at most $r$ is unchanged, because its expectation factors over the rows. This also holds for any mixture of masks. In particular the first $\lfloor r/2\rfloor$ powers of this same quadratic score match in expectation on the all-valid product law and any mixture of invalid product laws. Local feature moment matching alone therefore does not give exponentially small accepted mass for signed quadratic scores. The alphabets in this example are abstract scalars. They do not supply a raw Boolean counterexample.

## Boolean rows with full proper-moment matching

Let each row have $B$ raw Boolean coordinates. For each $i$ suppose a valid law $\mu_i$ and an invalid law $\nu_i$ have disjoint supports, match all raw monomial moments of degree at most $B-1$, and $\nu_i(0)>0$.

The two laws must be uniform on the odd and even rows, respectively. To see this, their signed difference is orthogonal to every parity character except the full parity character. Since it is nonzero and the supports are disjoint, every positive entry equals the common positive mass of one law and every negative entry equals minus the common mass of the other. The zero input fixes which is the even law.

Suppose one attempts a cyclic residue separation. In row $i$, let $F_i$ have raw multilinear degree at most $s<B$ over $\mathbb Z/q$, be the constant $v_i$ on the valid support, and be the constant $n_i$ on the invalid support. Put $\Delta_i=n_i-v_i$. Then

$$
F_i(x)=v_i+\Delta_i\frac{1+\prod_{j=1}^B (1-2x_j)}2 .
$$

The displayed quotient has integer multilinear coefficients before reducing modulo $q$, so this identity uses no division in the residue ring. By uniqueness of the multilinear representative, the degree-$s+1$ coefficient vanishes. That coefficient is $\pm 2^s\Delta_i$, so $2^s\Delta_i=0$ in $\mathbb Z/q$.

All $\Delta_i$ therefore lie in the one cyclic subgroup of size $\gcd(q,2^s)\le2^s$. If $m\ge 2^s$, two of the $m+1$ prefix sums of $\Delta_1,\dots,\Delta_m$ coincide. Replacing the intervening nonempty block by invalid rows then leaves the globally summed residue equal to $\sum_i v_i$. One can choose a zero row in that block. Thus the modular argument for soundness cannot distinguish that invalid table from the valid residue. This statement concerns cyclic residue separation at full proper raw-moment matching. Exact integer equalities could still reject this particular invalid table using information beyond its residue.

Another basic degree obstruction applies without moment assumptions. For a prime $q$, a nonzero residue-fiber indicator $1-(F-b)^{q-1}$ that is sound on empty rows has raw Boolean degree at least $m$, since every monomial in its multilinear form must use a bit of every row. A raw degree-$s$ feature $F$ can therefore give such a sound nonempty fiber only if $s(q-1)\ge m$.

## Affine residue features under fewer moment constraints

Fix $1\le c\le B$. The previous matching assumption can be relaxed to matching Boolean moments through $B-c$ when the residue features are affine and

$$
B\ge c+(2c-1)2^{c-1}.
$$

In this case each shift $\Delta_i$ has additive order at most $2c$ in $\mathbb Z/q$. Consequently, if $m\ge\operatorname{lcm}(1,2,\ldots,2c)$, some nonempty block of invalid choices again produces the valid aggregate residue.

To prove the order bound, consider one row and write its feature as $F(x)=n+\sum_{j=1}^B a_jx_j$, with $n=F(0)$ and $D=v-n$. The conclusion is immediate if $D=0$, so take $D\ne0$. Every coordinate subcube with $c$ free coordinates has the same total probability under the two laws, since the indicator of its fixed coordinates has degree $B-c$. In particular, for every $c$-set of coordinates there is a nonempty subset with coefficient sum $D$: fix the other bits to zero, use positive mass of the invalid law at zero, and take a valid point in this subcube.

Some coefficient value must occur on at least $2c$ coordinates. Otherwise choose distinct indices greedily while maintaining that no subset of the selected coefficients sums to $D$. When $j<c$ indices have been chosen, the forbidden new coefficient values belong to $\{D-\sum_{\ell\in S}a_\ell : S\subseteq[j]\}$ of cardinality at most $2^j$. The assumed multiplicities and already chosen indices exclude at most $(2c-1)2^j+j<B$ coordinates. The greedy process would reach a $c$-set with no desired subset, a contradiction.

Choose two disjoint $c$-sets with the same repeated coefficient $a$. The subcube for the first set through zero contains a valid point with $t\in[1,c]$ nonzero bits, so $ta=D$. The subcube through that valid point varying the second set has positive invalid mass, hence contains an invalid point. It adds $u\in[1,c]$ nonzero bits on the second set, and $ua=-D$. Thus $(t+u)a=0$. The order of $D$ divides the order of $a$, which divides $t+u\le2c$. Across all rows every shift lies in the cyclic subgroup killed by $\operatorname{lcm}(1,2,\ldots,2c)$, so the prefix argument applies even with different affine features and different row laws.
