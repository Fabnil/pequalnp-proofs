# A sharper corank bound from binary polynomials on a parity mask

Use the model and notation of [DyadicLiftRank.md](DyadicLiftRank.md).
Let $\alpha=d/n$, $L=\log_2(1/\alpha)$,
$B=\binom nd$, $D=\sum_{i=0}^d\binom ni$, $A=D-B$ and $N=2^n$.
The $D$ columns are sampled independently and uniformly with replacement
from the degree-at-most-$d$ evaluation columns on the Boolean cube.
Let $R$ denote the real corank.

**Theorem.** Suppose $2^{20}\log_2 n\le d=o(n)$. Uniformly for
integers $1\le t\le n/100$,

$$
\Pr[R\ge t]\le (C\alpha L)^t+e^{-\Omega(n)},\qquad
\mathbb E R=O(\alpha L)
\tag{1}
$$

with absolute constants. The lower cutoff is a convenient sufficient
condition. For example $d=\lfloor n^{2/3}\rfloor$ gives failure
probability $O(n^{-1/3}\log n)$.

The central change to [DyadicRankRate.md](DyadicRankRate.md) is
to compress the **masked** binary polynomial directly. Reserve a
block of variables where the shifts vanish. On sufficiently many
fibers over the other variables, the binary polynomial is biased.
Recording derivatives only within this block preserves the same
parity mask at the highest derivative degree. We bound the resulting
loss of information on the other variables by projecting sets of
twice the desired size onto their random halves.

## 1. Balanced shift tuples

Write $\delta_0=2^{-30}$ and put

$$
 k=\lfloor L-\log_2 L\rfloor-30,\quad M=2^k,\quad
 \epsilon=1/M,\quad c=2^{-1-kM/2}.
$$

Eventually $k\ge1$ and $k\to\infty$. In particular,

$$
 \alpha kM\le\delta_0,\qquad 1/M\le2^{31}\alpha L,\qquad
 kM=o(n).
 \tag{2}
$$

Reserve a fixed block $C_0\subseteq[n]$ of size $b=\lfloor n/8\rfloor$.
Let $Y=[n]\setminus C_0$ and $m=|Y|$. At level $1\le j\le k$
choose $j-1$ independent uniform XOR shifts supported on $Y$.
Their values at index $i$ form a pattern $h_i\in\mathbb F_2^{j-1}$,
zero on $C_0$. Write $J=2^{j-1}$ and define $H(S)=\sum_{i\in S}h_i$.
Call the tuple balanced if each nonzero linear combination of the
shifts has between $m/3$ and $2m/3$ ones on $Y$. By Hoeffding and a
union bound the probability of failure is at most
$2J\exp(-m/18)=o(c)$. Each such combination has between $1/4$
and $3/4$ of each bit value on both $Y$ and $[n]$.

**Mask estimate.** Fix a balanced tuple. On either ground set
$Y$ or $[n]$, for every integer $d/2\le s\le d$ and every
$a\in\mathbb F_2^{j-1}$, the fraction of $s$-sets with pattern
$H(S)=a$ is between $1/(2J)$ and $2/J$. More precisely, choose
a uniform $2s$-set $T$, then choose a uniform $s$-subset $S$ of
$T$. Except for an $o(1/J)$ fraction of $T$, the conditional
pattern probabilities are $(1+o(1))/J$ for every $a$.

To see this, sample $T$ without replacement. For a fixed nonzero
combination the population fraction of ones is in $[1/4,3/4]$.
The chance that the sample fraction is outside $[1/8,7/8]$ is
at most $2e^{-s/64}$. For example, expose the $2s$ entries
sequentially. The martingale of the conditional expected final
number of ones has increments bounded by one, since the two
possible next bits give predictions differing by at most one.
Azuma's inequality with deviation $s/4$ gives this estimate.
A union bound over combinations costs at most $2Je^{-s/64}$.

On a good $T$, pair its entries uniformly at random and take one
uniform independent choice from each pair. This produces a uniform
$s$-subset. The expected sign of any fixed nonzero combination
on the selected subset vanishes conditional on the pairing if
a pair has two different bits. Initially each bit occurs at least
$s/4$ times. During the first $\lfloor s/16\rfloor$ pair exposures,
each bit still occurs at least $s/8$ times, so the conditional
chance of a mixed pair is at least $1/128$. Thus the absolute
expected sign is at most $e^{-s/4096}$. The identity

$$
 \mathbf1_{H(S)=a}=\frac1J\sum_{u\in\mathbb F_2^{j-1}}
                         (-1)^{u\cdot(H(S)+a)}
$$

gives the conditional claim. Indeed $J\le n$ and
$s\ge2^{19}\log_2 n$, making both error estimates negligible even
after multiplication by $J^2$. The unconditional bounds follow
by averaging. The claim for $j=1$ is automatic.

## 2. How much information survives on a family of fibers?

Let $E\subseteq\mathbb F_2^Y$ have relative size at least
$\eta=2^{-4-kM}$. For $d/2\le s\le d$ and any pattern $a$, consider
the evaluations on $E$ of the monomials $y^S$ for $|S|=s$ and
$H(S)=a$. Their rank deficiency over $\mathbb F_2$, meaning the
number of monomials minus the rank, is at most

$$
 \left(128\delta_0+o(1)\right)\frac{\binom ms}{J}.
 \tag{3}
$$

Process all squarefree monomials on $Y$ in colexicographic order.
Thus $T$ precedes $S$ if the largest index where they differ belongs
to $S$. Retain an index when its evaluation on $E$ increases the span.
The retained family $\mathcal D$ has size $|E|$ because all
monomials span all functions on the cube and thus on $E$.
It is downward closed. Indeed, if $S$ was skipped, express its
evaluation by earlier ones, then multiply by $y_i$ for $i\notin S$.
For any earlier $T$, the largest differing index belongs to $S$
and differs from $i$, so it still witnesses that $T\cup\{i\}$
precedes $S\cup\{i\}$. The identity $y_i^2=y_i$ handles a repeated
variable. Thus $S\cup\{i\}$ is also skipped.

Let $p$ be the fraction of $2s$-sets in $\mathcal D$.
Take $\ell=\lfloor m/(8s)\rfloor$ independent uniform $2s$-sets
and let $U$ be their union. It has size at most $m/4$ and is
uniform conditional on its size, by symmetry. In a down-set
the fraction retained at each level is nonincreasing, by
coupling adjacent levels along a random permutation. Since
$\mathcal D$ has cube density at least $\eta$, every level of
size at most $m/4$ has retained fraction at least
$\eta-e^{-m/8}\ge\eta/2$ for large $n$, by the binomial tail
bound and (2). If $U$ is retained, every constituent set was
retained. Consequently

$$
 p^\ell\ge\Pr[U\in\mathcal D]\ge\eta/2,\qquad
 1-p\le\frac{\ln(2/\eta)}{\ell}\le64\delta_0.
$$

Here $\ell\ge1/(32\alpha)$ eventually and
$\ln(2/\eta)=(5+kM)\ln 2\le2kM$ eventually.

Now choose $T,S$ as in Section 1 on $Y$. If $S\notin\mathcal D$,
then $T\notin\mathcal D$. For good $T$ the conditional chance of
$H(S)=a$ is at most $2/J$. Thus

$$
 \Pr[S\notin\mathcal D,\ H(S)=a]\le 2(1-p)/J+o(1/J).
$$

All the retained monomials stay independent in any subfamily.
This proves (3), uniformly even if $E$ was selected using the tuple.

## 3. Compression on the reserved variables

Fix a balanced tuple and a pattern $a$. Consider binary polynomials

$$
 p(x)=\sum_{\substack{|S|=d\\ H(S)=a}}p_S x^S .
$$

Put $\beta=c^2/2=2^{-3-kM}$. We claim that the number of such
polynomials with $|\mathbb E_x(-1)^{p(x)}|\ge\beta$ is at most

$$
 2^{B/(16J)}.
 \tag{4}
$$

Write $x=(z,y)$ with $z$ on $C_0$ and $y$ on $Y$. At least an
$\eta=\beta/2$ fraction of $y$ satisfy
$|\mathbb E_z(-1)^{p(z,y)}|\ge\beta/2$, by averaging absolute
biases. Let $E$ consist of these $y$.

For each $0\le q\le d/2$ choose a subset $E_q\subseteq E$ whose
rows form a basis of the row space of evaluations on $E$ of
**all** degree-$(d-q)$ squarefree monomials on $Y$. Then
$|E_q|\le\binom m{d-q}$. The decoder will be given these sets
explicitly together with one conditional bias sign for each
$(q,y)$ with $y\in E_q$. This costs $o(B/J)$ bits, including
lengths, since

$$
 \binom m{d-q}\le (m/n)^{d-q}\binom n{d-q}
      \le e^{-d/18}B
$$

for all sufficiently large $n$, using $m/n\le8/9$ and
$d-q\ge d/2$. We can store each address and each list length
in $O(n)$ bits, and $ndJ e^{-d/18}\to0$.
Record directly the coefficients of $p$ on sets using more than
$d/2$ coordinates in $C_0$. These cost $o(B/J)$ bits as well.
Indeed the chance a uniform $d$-set uses that many is at most
$2^d(b/n)^{d/2}\le2^{-d/2}$ by exposing an ordered sample and
union bounding over positions.

Choose

$$
 \rho=2^{-2k-6},\qquad
 r=\left\lceil\log_2\left(1+\frac{8}{\rho\beta^2}\right)\right\rceil
   =2k+16+2kM\le4kM
$$

for all sufficiently large $n$. Use $r$ independent uniform
directions supported on $C_0$ and all their nonempty combinations,
as in [DyadicRankRate.md](DyadicRankRate.md). For each fixed
$y\in E$ and each $z$, the sign of the average of the derivative
signs, adjusted by the conditional bias sign, predicts
$(-1)^{p(z,y)}$ with error probability at most
$4/((2^r-1)\beta^2)\le\rho/2$. This uses pairwise independence
and a fixed tie rule.

Store the $r$ directions and their $r$ binary derivative
polynomials. The terms of degree $d-1$ in any such derivative
arise by removing one variable in $C_0$, so they have pattern
$a$ because $h_i=0$ there. By Section 1 this takes at most
$2\binom n{d-1}/J$ bits per derivative. The degrees at most
$d-2$ take at most $4\alpha^2B$ bits by the consecutive binomial
ratios for large $n$. Thus the total cost including directions is

$$
 r\left(n+2\binom n{d-1}/J+4\alpha^2B\right)
 \le \left(16\delta_0+o(1)\right)B/J.
$$

We used $\binom n{d-1}\le2\alpha B$, (2), $\alpha J\to0$
and $B$ growing faster than any fixed power of $n$. All derivatives
along combinations of the directions are recovered by telescoping.

The decoder needs the predictions at $(z,y)$ for $y\in E_q$
and $|z|\le q$, over all $q\le d/2$. The total number of these
indexed queries is at most

$$
 \sum_{q\le d/2}\binom m{d-q}\sum_{i=0}^q\binom bi
 \le 2\sum_{q\le d/2}\binom m{d-q}\binom bq\le2B ,
$$

since $d=o(b)$. The sets $E_q$ were fixed before choosing the
directions. By the pointwise prediction estimate, some choice of
directions makes at most $\rho B$ errors in total. Recording all
error positions costs at most $2B H_2(\rho)+1=o(B/J)$ bits by
padding the query list to length $2B$ and using the binomial
entropy bound. Thus all queried values are recovered exactly.

It remains to justify decoding the coefficients from these values.
Proceed in decreasing order of $q$, starting with the directly
recorded high degrees in $z$. Write

$$
 p(z,y)=\sum_{I\subseteq C_0}z^I p_I(y).
$$

At step $q$, for each $y\in E_q$ subtract the known terms with
$|I|>q$. Values at $|z|\le q$ now determine $p_I(y)$ for $|I|=q$
by triangular inversion in the $z$ variables. For any such $I$,
$p_I$ is homogeneous of degree $d-q$ and every monomial has pattern
$a$. The evaluation map on $E_q$ has the same kernel as on $E$
even when restricted to this pattern, since the rows on $E_q$
span all rows on $E$ before restricting coordinates. Hence (3)
bounds the number of extra free bits needed to recover $p_I$.
Use a fixed Gaussian elimination order and record those free
coordinates. Summing over $I$ and $q$, the cost is at most

$$
 (128\delta_0+o(1))\sum_{q\le d/2}
 \binom bq \binom m{d-q}/J\le(128\delta_0+o(1))B/J .
$$

No description of the full set $E$ is needed. All field lengths
are fixed or recoverable from the supplied row lists. Padding to
a common length, the total is at most $B/(16J)$ bits for large
$n$, proving (4).

## 4. Lifts and real corank

Suppose some lift $f$ of a binary word $g$ satisfies
$|\mathbb E_x e_j(f(x))|\ge\epsilon$ for some $1\le j\le k$.
The differencing argument in [DyadicLiftRank.md](DyadicLiftRank.md)
still works with shifts restricted to $Y$. In fact, for any phase
$F$ and uniform shift $h$ supported on $Y$,

$$
 \mathbb E_{x,h} F(x+h)\overline{F(x)}
   =\mathbb E_z|\mathbb E_y F(z,y)|^2
   \ge |\mathbb E_x F(x)|^2 .
$$

Iterating gives probability at least $c$ of absolute bias at
least $c$ after $j-1$ differences. Thus some balanced tuple has
this bias. At top degree the surviving mask consists of the
$d$-sets with pattern $a$ equal to the all-ones vector, and the
phase is $w(x)(-1)^{p(x)}$ with $p$ the corresponding part of
$g$. There are at most $2^{jA}$ lower-degree phases $w$.

For a fixed $w$, the maximal separated subfamily argument in
[DyadicLiftRank.md](DyadicLiftRank.md) gives at most
$(2/c^2)2^{B/(16J)}$ candidate $p$, using (4) since differences
of two masked polynomials remain in the same masked space.
At least $B/(2J)$ parity bits are in the mask by Section 1.
Thus the fraction of $g$ allowing such a lift at level $j$ is
at most

$$
 2^{kn+jA}(2/c^2)2^{B/(16J)-B/(2J)} .
$$

Here $jA\le2\delta_0 B/J$, by $A/B\le2\alpha$ and (2). Also
$kn+\log_2(2k/c^2)=o(B/M)$. Summing over levels gives an
exceptional fraction at most $2^{-B/(4M)}$ eventually.
Consequently every integer lift of a nonexceptional parity
word has zero density at most $2/M$ by cyclic Fourier inversion,
including the simultaneous control of odd multiples.

Applying Sections 1, 4 and 5 of
[GrowingDegreeRealRank.md](GrowingDegreeRealRank.md) gives

$$
 \Pr[R\ge t]\le (8/M)^t+e^{-\Omega(n)}
 + 8^t\left(2^{-2n}+e^{D^{-2}}2^{-B/(4M)}\right).
$$

Since $B/M$ grows faster than $n$, (2) proves (1), for example
with $C=2^{34}$. The mean follows by the same geometric summation
as in [DyadicLiftRank.md](DyadicLiftRank.md).

[MaskedDyadicRank.lean](MaskedDyadicRank.lean) proves
`exists_downset_bound`. For any set of rows $E$ it constructs a
down-set of size $|E|$ such that every monomial subfamily has
binary rank deficiency at most the number of its indices outside
this down-set. The counting estimate (3), the compression argument
and the probability bounds are text proofs. The earlier finite
Lean checks are described in the linked notes.
