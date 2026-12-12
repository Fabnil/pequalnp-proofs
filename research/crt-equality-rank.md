# Rank bounds for modular decoders of equality

Consider a weighted sum of Boolean gates with modulus $p^a r^b$ for distinct primes $p,r$ and an arbitrary accepting set. The gate inputs are $x,y\in\{0,1\}^n$. Assume that for each fixed $y$ the base-$p$ digits of the sum modulo $p^a$ are polynomials over $\mathbb F_p$ in $x$, with degree bounds $d_0,\ldots,d_{a-1}$. Assume that each bottom gate is an arbitrary Boolean function of $y$ and at most $B$ integer linear observations of $x$, each with at most $h$ distinct coefficients. The coefficients are independent of $y$. The size $s$ counts bottom gates and allows arbitrary multiplicities in the top sum.

If the circuit computes equality of $x$ and $y$, put $L=1+(p-1)\sum_jd_j$ and $D=r^b-1$. Then
\[
 D\log_2(s+1)+BhD\log_2(n+1)
 \ \ge\ \frac{n-3(2^L-1)}{L2^{L-1}}.
\]
In particular the lower bound is exponential for fixed parameters, with no assumption on the accepting set. At $L\le\eta\log_2 n$ for fixed $\eta<1$, it is $2^{\Omega(n^{1-\eta}/\log n)}$ for fixed $r,b,B,h$. The proof uses only the rank of a matrix over the other prime field and a finite polynomial identity.

## Diagonal matrices and cubes of simultaneous flips

The following lemma applies over any field. Let $M$ have rows and columns indexed by $\{0,1\}^n$, let $R=\operatorname{rank}M$, and let $Y$ be a nonempty subset of columns. Suppose $M(y,y)\ne0$ for $y\in Y$. For each $y\in Y$, take any $L$ disjoint nonempty blocks of coordinates. A simultaneous-flip cube through $y$ consists of all $2^L$ strings obtained by flipping the bits of $y$ in any subcollection of these blocks. Assume that the column $M(\cdot,y)$ has a zero on each such cube. Then
\[
 n\le (2^L-1)\bigl(\log_2(2^n/|Y|)+3\bigr)+L2^{L-1}\log_2 R.
\]

Write $A=\log_2R$ and $H=\log_2(2^n/|Y|)$. For $L=1$, every string other than $y$ is obtained by one nonempty flip, so the columns indexed by $Y$ are supported on distinct diagonal positions. This gives $n\le H+A$. For $L\ge2$, let $\ell=\lceil A+H+1\rceil\le A+H+2$. If $\ell>n$, the claimed inequality holds. Otherwise choose $\ell$ coordinates to be a prefix. In each suffix fibre consider the principal submatrix on the diagonal positions of $Y$. At most $R$ of its columns have no off-diagonal nonzero, since those columns are linearly independent. Over all suffix fibres they account for at most $R2^{n-\ell}\le |Y|/2$ diagonal positions. For each of the at least $|Y|/2$ other diagonal positions $(u,y)$ choose a prefix $u'\ne u$ with $M((u',y),(u,y))\ne0$.

One fixed ordered pair $u,u'$ works on a suffix set $Y'$ of size at least $|Y|/2^{2\ell+1}$ by pigeonhole. Define a new matrix on suffixes by
\[
 M'(x,y)=M((u,x),(u,y))\, M((u',x),(u,y)).
\]
Both factors are submatrices of $M$, so their ranks are at most $R$. The entrywise product has rank at most $R^2$, by multiplying two decompositions into rank-one matrices. The new diagonal is nonzero on $Y'$. Given $L-1$ nonempty disjoint suffix blocks, adjoin the disjoint prefix block where $u$ differs from $u'$. A zero of the old column on the resulting $L$-cube is a zero of one factor of the new column at a corresponding suffix corner. Thus $M'$ satisfies the hypotheses at $L-1$. Its new parameters obey $A'\le 2A$ and $H'\le H+\ell+1\le 2H+A+3$. The inductive upper bound on $n-\ell$, plus $\ell\le A+H+2$, gives the claimed inequality.

## Constructing the matrix from a modular sum

Let $P(x,y)$ be the sum modulo $r^b$, and let $Q_j(x,y)$ be its companion base-$p$ digits. Define the matrix over $\mathbb F_r$ by
\[
 M(x,y)=[P(x,y)=P(y,y)].
\]
On a simultaneous-flip cube through $y$ in the first argument, parameterize the chosen blocks by $L$ Boolean variables $u$. Every $x$ coordinate is an affine function of at most one $u_i$. The polynomials $f_j(u)=Q_j(x(u),y)-Q_j(y,y)$ have degree at most $d_j$ and vanish at zero. The indicator $I(u)=\prod_j(1-f_j(u)^{p-1})$ has degree below $L$. Its alternating sum over the Boolean cube vanishes because each monomial omits a variable. The term at zero is one. There is a nonzero mask with $I(u)=1$. At this corner $x(u)\ne y$, while the $p$-primary residues coincide with the diagonal. The circuit distinguishes the corner from the diagonal, so the $r$-primary residues differ. Thus $M$ has a zero on every cube required by the rank lemma, with every column eligible.

The $j$-th digit of $P$ is a polynomial of degree at most $r^j$ in the bottom bits. For nonnegative representatives $a_i$ of the weights, including a constant gate if needed, extract the coefficient of $z^{r^j}$ from $\prod_i(1+g_i((1+z)^{a_i}-1))$. Lucas's theorem identifies it with the digit. Testing the digit vector against the one at $(y,y)$ gives a polynomial of total degree at most $\sum_{j<b}(r-1)r^j=D$ in the bottom bits, whose coefficients may be arbitrary functions of $y$. On the bottom Boolean cube at most $(s+1)^D$ distinct monomials are needed. Each monomial uses at most $BD$ observations. One observation with at most $h$ different coefficients is specified by the $h$ counts of its selected coordinate classes, so it has at most $(n+1)^h$ values. Grouping rows by the combined counts bounds the rank of each monomial contribution by $(n+1)^{hBD}$. The rank bound follows by summing, since the coefficients and residual dependence on $y$ do not affect that row count.

## Allowing exceptional gates

Suppose the degree bound holds for the weighted sum omitting $t$ bottom gates. Those exceptions can have arbitrary gate functions and coefficients within the stated observation budget. Take $d\le Bh t$ to be the number of all their coefficient classes across their observations of $x$. Represent each coordinate by its membership vector in these $d$ classes. In a block of $K=O(d\log(d+2)+1)$ coordinates, there are $2^K$ subsets but at most $(K+1)^d$ possible sums of membership vectors. Choose $K$ so that $2^K>(K+1)^d$. Two different subsets have the same sum. Remove their intersection to get disjoint sets $U,V$ with the same sum, with $U\cup V\ne\varnothing$. Encode one new bit by copying it on $U$, copying its complement on $V$, and setting all other coordinates of the block to zero. Use the same encoding of a new $y$ bit on the second side. This keeps an equality predicate on the new bits and makes each exceptional observation of $x$ constant. Independent blocks give $n'=\lfloor n/K\rfloor$ new bits per side.

For each fixed new $y$, the omitted part of the sum now contributes a constant. The good digit polynomials preserve their degrees under the literal substitutions. Adding the constant converts each digit into a function of the old base-$p$ digits, represented by an interpolation polynomial of degree at most $p-1$ in each digit. Thus each resulting digit has degree at most $(p-1)\sum_j d_j$. For the rank upper bound, the restricted observations still have at most $(n+1)^h$ values, counted on the original coordinate classes. Apply the rank lemma in dimension $n'$ and use these original range bounds on its left-hand side. With fixed field and degree parameters this gives $\log_2(s+1)\ge\Omega(n/((t+1)\log(t+2)))-O(\log n)$, also for bottom gates with arbitrary dependence on $y$. If all exceptional observations are fixed-modulus counts, the block length improves to $O(t+1)$. Collect the coefficients of the at most $Bt$ linear forms in a finite group $(\mathbb Z/M\mathbb Z)^{Bt}$ for a fixed common multiple $M$ of the moduli. The Davenport bound supplies a nonempty subset summing to zero in this group within each block, so only positive copies are needed. [Davenport bound](https://encyclopediaofmath.org/wiki/Davenport_constant)

## An ordered graph application

Equality is a projection with constants and literals of the existing sum-index probe. Use two Boolean pairs per source coordinate, with pair products $x_i(1-y_i)$ and $(1-x_i)y_i$, and select the sum-zero coordinate. The resulting bit is equality. Each source bit is copied a constant number of times, so the observation vocabulary remains bounded after substitution. A bottom prime-power gate of characteristic $p$ becomes a polynomial of degree at most $p^c-1$ for bottom modulus $p^c$, and the top $p$-primary digits have degree at most $p^{a-1}(p^c-1)$. Hence even a shared constant-width rank-one graph from the sum-index construction forces an exponential bound for arbitrary accepting sets at a top modulus with exactly two prime factors and a common prime-power bottom drawn from one of the two characteristics.

The simultaneous-flip argument extends the product over merged cubes in Wittcop's depth-two bounds for AND to matrices. Equality supplies a distinguished point in each column. The induction uses matrix rank, so the argument includes bounded-observation bases that can compute AND with one gate. Its dependence on the frozen degree allows degree growing with the input. Lean checks the alternating-sum cancellation and its nonzero-witness consequence. The squeeze on matrix rank, polynomial expansion of residue tests, and transfer to ordered cuts are written proofs. [Wittcop, *Composite Top, Prime Bottom*](https://www.academia.edu/181370153/Composite_Top_Prime_Bottom_AND_in_Depth_Two_MOD_6_Circuits) · [Lean](CRTCubeSupport.lean) · [Axiom audit](crt-cube-support-audit.log)
