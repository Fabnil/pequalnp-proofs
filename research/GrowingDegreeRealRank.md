# Full real rank at the dimension threshold for growing degree

Let
$$
 V=\{0,1\}^n,\quad N=2^n,\quad D=\sum_{j=0}^d\binom nj,\quad
 v_d(x)=\bigg(\prod_{i\in S}x_i\bigg)_{S\subseteq[n],\,|S|\le d}.
$$
Let $X_1,\ldots,X_D$ be independent uniform points of $V$,
sampled with replacement.

**Theorem.** Let $R=D-\operatorname{rank}_{\mathbb R} (v_d(X_1),\ldots,v_d(X_D))$. There are absolute constants
$A,c>0$ such that, uniformly for all sufficiently large $n$,
$2\le d\le10^{-4}n$ and integers $1\le t\le n/100$,
$$
 \Pr[R\ge t]\le (A d/\sqrt n)^t+e^{-cn}.
 \tag{1}
$$
In particular for every degree sequence $2\le d=o(\sqrt n)$
both the failure probability and the expected real corank are
$O(d/\sqrt n)=o(1)$. The same failure bound applies to linear
independence for any smaller sample by taking a prefix.
At $d=\lfloor n^{1/3}\rfloor$ the exact dimension threshold
works with failure $O(n^{-1/6})$. The estimate (1) need not
give a nontrivial bound when $d$ is of order $\sqrt n$
or larger.

[Luh](https://arxiv.org/abs/2609.23858) proves high-probability
independence at this threshold for each fixed degree.
[Anthony, Section 6](https://arxiv.org/html/2610.34378v2#S6) asks
about the growing degrees for which this remains true.
We use Anthony's uniform binary estimates and a last-sample
exposure as in Luh's approach. The new step is to transfer an
edge property of a typical binary polynomial to the zero set of an
integer kernel polynomial. An influence bound of
[Grebennikov](https://arxiv.org/html/2610.08708v2#S1) then suffices
directly. This avoids an exponential degree loss from applying
anticoncentration through a matching of monomials. A Fourier average
rules out short column relations with high probability. Exchangeability
then turns this exposure into the full tail estimate.

## 1. Near-square sampling and transfer to the binary kernel

Assume $2\le d\le 10^{-4}n$, which will hold eventually in (1).
Take an integer $1\le s\le n/100$ and $r=D-s$.
For a binary polynomial $g$ of degree at most $d$, put
$$
 b_g=\mathbb E_{x\in V}(-1)^{g(x)},\qquad
 \delta=2^{-\lceil 3\log_2 D\rceil}\le D^{-3}.
$$
Uniform binary polynomials have independent fair coefficients in
the multilinear monomial basis. These monomials are linearly
independent, by triangular evaluation at the subsets of size at
most $d$. Thus a nonconstant binary polynomial has $|b_g|<1$.

We use the following estimate of
[Anthony, Lemma 5](https://arxiv.org/html/2610.34378v2#S3.SS3),
uniform in this degree range and $1\le r\le D$.
$$
 \mathbb E_g\Big[(1+|b_g|)^r
       \mathbf1_{\delta\le |b_g|<1}\Big]\le N^{-2}.
 \tag{2}
$$
Let $K$ be the space of binary polynomials vanishing on all
of $X_1,\ldots,X_r$. Each fixed $g$ belongs to $K$ with
probability $2^{-r}(1+b_g)^r$. Consequently the expected
number of nonzero words in $K$ with $|b_g|\ge\delta$ is at
most $2^s N^{-2}$. The constant one contributes zero, and the
constant zero was excluded. For $|b_g|<\delta$ the probability
is at most $2^{-r}e^{r\delta}\le2^{-r}e^{D^{-2}}$.

In particular, for **any fixed exceptional family** $\mathcal E$
occupying at most an $\eta$ fraction of the binary polynomial space,
$$
 \Pr[(K\setminus\{0\})\cap\mathcal E\ne\varnothing]
 \le 2^s\left(N^{-2}+e^{D^{-2}}\eta\right).
 \tag{3}
$$
This is a first-moment bound. It requires no uniform distribution
assumption on the random kernel.

The same estimates give
$$
 \mathbb E |K| \le 1+2^s(N^{-2}+e^{D^{-2}}).
$$
The dimension of $K$ is at least $s$, and is at least $s+1$
if the first $r$ sampled columns are dependent over the binary
field. Since $2^{\dim K}=|K|$, we get
$$
 \Pr[\operatorname{rank}_{\mathbb F_2}<r]
 \le 2^{-s}+N^{-2}+e^{D^{-2}}-1.
 \tag{4}
$$
Binary independence implies real independence by an odd minor.
The proof below needs (3) alone and works even when the prefix
is dependent.

## 2. Most binary polynomials have many changing neighbors

Write $x^{(i)}$ for $x$ with bit $i$ flipped. Define
$$
 L_g(x)=|\{i:g(x^{(i)})\ne g(x)\}|.
$$
At each fixed $x$, condition on the coefficients of degrees
other than one. The change in direction $i$ over $\mathbb F_2$
equals the coefficient of $x_i$ plus a fixed bit independent
of the linear coefficients. Therefore $L_g(x)$ for uniform
$g$ is exactly $\operatorname{Bin}(n,1/2)$. Hoeffding's
inequality gives $\Pr_g[L_g(x)<n/4]\le e^{-n/8}$.

Put $\eta=e^{-n/16}$. Averaging over $x$ and applying
Markov's inequality shows that at most an $\eta$ fraction of
the binary polynomial space has
$\Pr_x[L_g(x)<n/4]>\eta$. Applying (3), with probability
at least $1-2^s(N^{-2}+e^{D^{-2}}\eta)$ every nonzero $g\in K$
satisfies
$$
 \Pr_x[L_g(x)<n/4]\le\eta.
 \tag{5}
$$
The distinction between the two averages matters. There is no
claim of independence between different vertices of the cube.

## 3. From a binary kernel to real anticoncentration

For any real polynomial $P$ of degree at most $d$, put
$Z_P=\{x\in V:P(x)=0\}$. In the convention
$$
 I(Z)=\mathbb E_x\,|\{i:\mathbf1_Z(x^{(i)})\ne\mathbf1_Z(x)\}|,
$$
[Grebennikov, Theorem 1.7](https://arxiv.org/html/2610.08708v2#S1)
gives $I(Z_P)\le C d\sqrt n$ for an absolute $C$.
The change from $\{0,1\}$ to $\{-1,1\}$ is coordinatewise
affine and preserves the degree bound and all edges. The indicator
of the complement has the same influence. An elementary derivation
specialized to zero sets is included below.

On (5), let $P$ be **any** multilinear degree-at-most-$d$
integer polynomial vanishing on the first $r$ samples and having
at least one odd coefficient. Reducing the monomial coefficients
modulo two gives a nonzero $g\in K$. At each $x\in Z_P$,
one has $g(x)=0$. If $g(x^{(i)})\ne g(x)$, the integer
$P(x^{(i)})$ is odd, hence nonzero. Except on the exceptional
$\eta$-fraction of the entire cube, every vertex of $Z_P$
therefore has at least $n/4$ neighbors outside $Z_P$. Thus
$$
 \tfrac n4(\Pr_x[P(x)=0]-\eta)\le I(Z_P)\le C d\sqrt n,
 \qquad
 \Pr_x[P(x)=0]\le\eta+4Cd/\sqrt n .
 \tag{6}
$$
This estimate is simultaneous for all such integer polynomials.
The property is enforced in the original zero-one monomial basis,
before any change to sign coordinates.

## 4. Short column relations are exponentially unlikely

This part concerns dependencies **among columns**, whereas $K$
in (3) is a space of polynomials annihilating the columns. Let
$U$ count the nonempty subsets of the $D$ sample positions
of size at most $D/4$ whose columns sum to zero over
$\mathbb F_2$. Singleton relations are impossible because every
column has a constant coordinate equal to one.

For any fixed subset of $k$ positions, average
$(-1)^{\sum_j g(X_j)}$ over uniform $g$, summing in the exponent
over the chosen positions. This average is one precisely when
the sum of the corresponding columns is zero, and zero otherwise.
Indeed, if any coordinate of that sum is nonzero, flipping the
corresponding coefficient of $g$ pairs opposite signs. Averaging
over the independent samples therefore gives relation probability
$\mathbb E_g b_g^k$. Consequently
$$
 \mathbb E U
 \le \mathbb E_g\sum_{k=2}^{\lfloor D/4\rfloor}
                     \binom Dk |b_g|^k .
$$
We split this expectation into three parts.

- The two constant polynomials contribute at most
  $2^{1-D}\sum_{k\le D/4}\binom Dk\le2e^{-D/8}$
  by the binomial tail bound.
- For $\delta\le|b_g|<1$, the sum is bounded by
  $(1+|b_g|)^D$. Thus (2) at exponent $D$ bounds the
  contribution by $N^{-2}$.
- For $|b_g|<\delta$, use
  $\sum_{k\ge2}\binom Dk |b_g|^k \le D^2 b_g^2 e^{D\delta}$.
  We have $\mathbb E_g b_g^2=1/N$. Indeed, the two-sample
  relation probability computed above equals the collision
  probability, since the linear coordinates distinguish every
  pair of cube vertices.

Hence
$$
 \Pr[U>0]\le 2e^{-D/8}+N^{-2}+D^2 e^{D^{-2}}/N=e^{-\Omega(n)}.
 \tag{7}
$$
The exponential estimate uses $D\ge\binom n2$ and
$\log_2 D<0.0015n$ in the stated degree range, as in
[Anthony, equation (18)](https://arxiv.org/html/2610.34378v2#S3.SS3).

If $U=0$, every nonzero real column relation has support
larger than $D/4$. Indeed, a relation on a prescribed support
implies a nonzero rational relation on a subset of that support
by Gaussian elimination over the rationals. Clearing denominators
and dividing by the gcd gives a primitive integer relation.
Its reduction modulo two is a nonzero binary relation supported
on a subset of the original support. The same reasoning applies
to any subcollection, by extending its relation by zero.

## 5. Exchangeability and rank-preserving deletions

Fix $1\le t\le n/100$ and condition temporarily on a realization
with $R\ge t$ and $U=0$. Delete $t$ sample positions one by
one, each chosen uniformly among the remaining positions.
After $j<t$ successful rank-preserving deletions the current
rank is at most $D-t<D-j$, so there is a nonzero real relation.
Every member of its support can be removed without reducing the
rank. By (7) and the deterministic implication following it, on
this realization the support contains more than $D/4$ positions.
Thus each conditional success probability is at least $1/4$,
and the probability of $t$ successes is at least $4^{-t}$.

All deletions preserve rank exactly when the remaining columns
span the original sample, since ranks cannot increase upon
deletion. By exchangeability the unconditional probability of
this event is the probability that the last $t$ sample columns
all belong to the real span of the first $D-t$. Write $H_t$
for this last event. We have shown
$$
 \Pr[R\ge t]\le \Pr[U>0]+4^t\Pr[H_t].
 \tag{8}
$$

Apply (3) and (5) to the first $r=D-t$ columns, with $s=t$.
Regardless of their rank, fewer than $D$ columns have a nonzero
annihilating coefficient vector. As above, the integral constraint
matrix gives a primitive integer vector. Its polynomial $P$
has an odd coefficient. Choose it by a fixed rule using only
the prefix. On the event (5), a fresh uniform column belongs to
the real span of the prefix with probability at most
$\eta+4Cd/\sqrt n$ by (6). The remaining $t$ samples are
conditionally independent given the prefix. Therefore
$$
 \Pr[H_t]\le 2^t(N^{-2}+e^{D^{-2}}\eta)
                 +(\eta+4Cd/\sqrt n)^t .
$$
Inserting this in (8) proves (1). In particular
$8^t\eta\le\exp[-(1/16-(\ln 8)/100)n]$ and
$\eta\le d/\sqrt n$ for large $n$.

For $d=o(\sqrt n)$, the ratio $A d/\sqrt n$ tends to zero.
Sum (1) up to $t_0=\lfloor n/100\rfloor$ and bound the remaining
contribution to the mean by $D\Pr[R\ge t_0]$. This is exponentially
small because $D=\exp(o(n))$ in this range. Thus
$\mathbb E R=O(d/\sqrt n)$.

Equivalently, $D$ independent random order-$d$ tensor powers
of uniform sign vectors of length $n+1$ are linearly independent
over $\mathbb R$ with the same probability. Indeed, for a sign
vector $y$, divide its tensor by $y_{n+1}^d$. Its coordinates
are all the squarefree monomials of degree at most $d$ on
the $n$ signs $y_i y_{n+1}$, with repetitions. Each such
monomial occurs by padding with copies of the last index.
These signs are uniform, and substituting signs for bits gives
an invertible triangular change of basis in degree at most $d$.
This is the reduction in [Luh](https://arxiv.org/abs/2609.23858).

Full rank with high probability does not imply the full
threshold-function enumeration conjecture. For that application
one would also need to control the extra cube columns in the spans
of almost-full sets. The bound (6) is a fraction of the cube and
can leave exponentially many such columns.

## Scope of the Lean verification

[GrowingDegreeRealRank.lean](GrowingDegreeRealRank.lean) proves
the finite exceptional-family union bound from per-word weights,
the estimate using excess kernel size, the gradient identity and
uniformity under linear perturbation, and the deterministic
transfer from odd neighbor changes to zero-set boundary size.
It also checks binary character orthogonality and the $4^{-t}$
bound for successive deletions under the removable-fraction
hypothesis. The code takes the sampling weights and kernel sizes
as inputs. The bias estimate, concentration tail, zero-set influence
theorem, rank interpretation and probabilistic exchangeability
argument are proved or cited in the text. The asymptotic conclusion
(1) has a text proof.

## Appendix. The zero-set influence estimate

Here is a direct specialization of the multiplication-matrix
argument in [Grebennikov, Section 2](https://arxiv.org/html/2610.08708v2#S2).
Work on the sign cube in the orthonormal Fourier basis
$\chi_S$, with uniform probability. Let $z=\mathbf1_{P=0}$
and let $V_k$ be the space spanned by $\chi_S$ for
$|S|\le k$, zero for negative $k$. For each $0\le k<n$
consider multiplication by $z$ from $V_k$ followed by projection
onto $V_k^\perp$. Its operator norm is at most one. Its kernel
contains the following two subspaces with disjoint supports:
$$
 P V_{k-d},\qquad
 \{h\in V_{k-d}:Ph=0\}.
$$
The first is supported where $P\ne0$ and is annihilated by $z$.
On the second, $z$ acts as identity. Their dimensions sum to
$\dim V_{k-d}$ by rank-nullity. Thus the squared Frobenius
norm is at most $\dim V_k-\dim V_{k-d}$.

The matrix entry in row $A$, column $B$ is
$\widehat z(A\triangle B)$. Summing the squared entries over
$k$, then dividing by $2^n$, gives
$$
 \sum_S\widehat z(S)^2
   \mathbb E_{B\subseteq[n]}[(|B\triangle S|-|B|)_+]\le d.
$$
Here $B$ is uniform. Each $A,B$ occurs at the cuts
$|B|\le k<|A|$, and each dimension increment on the right
is charged at most $d$ times. For $m=|S|$, the difference
of cardinalities is a sum $Y$ of $m$ independent uniform signs.
By symmetry $\mathbb E Y_+=\frac12\mathbb E|Y|$, and
$\mathbb E|Y|\ge\sqrt{m/3}$ follows from the moment interpolation
$(\mathbb E Y^2)^3\le(\mathbb E|Y|)^2\mathbb E Y^4$ with
$\mathbb E Y^2=m,\ \mathbb E Y^4\le3m^2$, treating $m=0$
separately. Finally Parseval on each edge difference gives
$$
 I(Z_P)=4\sum_S |S|\widehat z(S)^2\le 8\sqrt3\,d\sqrt n .
$$
This suffices for (6) with an explicit absolute constant.
