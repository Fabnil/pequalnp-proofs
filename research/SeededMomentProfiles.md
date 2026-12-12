# Short-seed hard profiles from closed sets of moment columns

Write $X=\{0,1\}^n$, $N=2^n$, $1\le d<n$, and
$D=\sum_{j\le d}\binom nj$. The column $v(x)$ has one coordinate
$m_T(x)=\prod_{i\in T}x_i$ per subset $T\subseteq[n]$ of size at
most $d$. It is convenient to view the same zero-one array modulo
two, over $\mathbb Q$, or over $\mathbb R$.

**Theorem.** Fix $0<\alpha<1/2$, and let $d=\lfloor\alpha n\rfloor$.
For all sufficiently large $n$, there is a sampler using exactly
$nD$ fair bits for Boolean labels on $n+1$ inputs with the following
properties.

- Every sampled label is a strict degree-at-most-$d$ polynomial
  threshold function. It is the unique $[0,1]$-valued label with
  its exact degree-at-most-$d$ AND moment profile.
- The exact profile has min-entropy at least
  $$
  D\log_2(N/D)-D-nL,\qquad
  L=\left\lceil\frac{D\ln(N+1)}{2^{d+1}-1}\right\rceil.
  \tag{1}
  $$
  The error $D+nL$ is $O_\alpha(D)$, so the entropy lower bound
  is $(1-h_2(\alpha)-o(1))nD$, with $h_2$ the binary entropy.
- With probability at least $1-2^{-\Omega_\alpha(nD)}$, every
  representative of the sampled profile needs $\Omega_\alpha(D)$
  gates in the full binary basis, with unrestricted fan-out and
  depth.
- Generation of the polynomial and of the full explicit profile
  takes time polynomial in $N$ and $D$ using standard binary
  integer arithmetic. At fixed $\alpha$, this is polynomial in
  the seed length. A variant below computes the polynomial in
  time polynomial in $n,D$ even at many sublinear orders.

The $n+1$-bit profile has
$D+\sum_{j\le d-1}\binom nj$ coordinates, between $D$ and $2D$.
The original sampler from independent labels uses $2^n$ bits
on $n$ inputs. Here $nD \le n2^{h_2(\alpha)n}=o(2^n)$.
[Previous independent-label result](RegularBasisFourier.md)

## 1. A span occupies at most its fraction of the total rank

For every $a\in X$, evaluation on the ball
$B_a=\{x:|x\oplus a|\le d\}$ is a coordinate system for the
degree-at-most-$d$ multilinear polynomial space, including over
$\mathbb F_2$. At $a=0$ it is triangular in the subset order
with diagonal one. Complementing any coordinate is an involution
on this polynomial space, so the same holds at every $a$.
Thus the $D$ columns in any ball are independent. Every $x$
belongs to exactly $D$ of the $N$ indexed balls.

Let $W$ have dimension $r$ and let $S_W=\{x:v(x)\in W\}$.
Each ball meets $S_W$ in at most $r$ points, by linear
independence. Counting incidences yields
$$
D|S_W|=\sum_a|B_a\cap S_W|\le Nr.
\tag{2}
$$
This argument applies to any indexed regular cover by independent
sets, over any field.

## 2. An adaptive short-seed sampler for independent columns

At step $r$, scan the available points with columns outside the
span of the first $r$ selections, in a fixed address order. Let
$m_r$ be the number available. Use the next $n$ fair bits to
select a rank modulo $m_r$. By (2) there are at least
$N(D-r)/D>0$ available points whenever $r<D$. Each allowed
point has conditional probability at most
$$
\frac{\lceil N/m_r\rceil}{N}
\le \frac{2}{m_r}\le \frac{2D}{N(D-r)}.
$$
After $D$ steps the selected columns are a binary basis. A fixed
ordered sequence has probability at most $(2D/N)^D/D!$.
Forgetting order, each resulting $D$-element set $R$ has
probability at most $(2D/N)^D$.

## 3. Deleting few points gives a set with no extra real-span columns

The smallest size of a nonempty binary dependence among the columns
is at least $2^{d+1}$. Here is an induction proof of the lower
bound. A dependent set $A$ satisfies
$\sum_{x\in A} m_T(x)=0\bmod2$ for all $|T|\le d$.
At $d=0$, its nonzero size is even and thus at least two.
At $d>0$, $A$ has distinct points by the same parity constraint.
Choose a coordinate that varies on $A$. Its two nonempty slices,
with that coordinate omitted, each have zero moments up to degree
$d-1$. To obtain the constraint on the one-slice multiply a test
monomial by that coordinate. For the zero-slice multiply by one
minus the coordinate. Induction yields at least $2^d$ points
per slice.

For any extra column $v(x)$, $x\notin R$, its unique expression
in the binary basis $R$ uses at least $2^{d+1}-1$ elements.
To hit all those supports, at each step delete a remaining element
belonging to the most as-yet-unhit supports. An average over the
original $D$ elements shows this hits at least a fraction
$(2^{d+1}-1)/D$ unless there are none left. Reaching step $L$
leaves fewer than
$$
N \exp[-L (2^{d+1}-1)/D] \le N/(N+1)<1
$$
unhit. Stop when all supports have been hit. The integer $L$
is only an upper bound, so the algorithm never needs to evaluate
or round a real logarithm. The range $d=\lfloor\alpha n\rfloor$ ensures
$1\le L<D$ for large $n$. This is a deterministic implementation of
the deletion argument of Martin Anthony. [Anthony, Lemma 1](https://arxiv.org/html/2610.34378v2#S2.SS3)

Let $S$ be the remaining set. Its columns are binary independent.
An outsider $x$ that was deleted from $R$ lies outside their
binary span by independence, and an outsider originally outside
$R$ lies outside their binary span by the hitting condition.
In either case the enlarged column set $S\cup\{x\}$ has full
column rank over $\mathbb F_2$. A witnessing minor is odd as an
integer. It follows that $v(x)$ lies outside the real span too.

Any given $S$ fixes the number $D-|S|\le L$ of deleted
points, so it can come from at most $N^L$ different bases.
Combining this with the sampler's basis probability yields (1)
as a min-entropy bound for $S$.

## 4. A single uniquely specified Boolean profile encodes this set

Construct an integer coefficient vector $p$ orthogonal to all
$v(x)$ for $x\in S$, and to none for $x\notin S$. Rational
Gaussian elimination first gives a basis $b_1,\ldots,b_\ell$
of the annihilator of the selected columns. It can be chosen
integer with each nonzero coordinate a signed minor of size at most
$D$. Solve
the pivot coordinates by Cramer's rule with one free coordinate
set to the pivot determinant and all others zero. Hadamard's
inequality bounds the bit lengths of such coefficients by
$O(D\log(D+1))$.

For $x\notin S$ the one-variable polynomial
$$
z\longmapsto\sum_{j=1}^{\ell} z^{j-1}\langle b_j,v(x)\rangle
$$
is nonzero because the column lies outside the real span.
It has at most $\ell-1$ roots. The union over all outsider
columns rules out at most $N(\ell-1)$ integers, so some
$z\in\{0,1,\ldots,N(\ell-1)\}$ works for every outsider.
Find the first such $z$ and put $p=\sum_jz^{j-1}b_j$.
The coefficients have bit length
$O(D\log(D+1)+\ell(n+\log(D+1)))$.
Scanning points, testing outsider constraints, and ordinary exact
linear algebra all run in time polynomial in $N,D$ and the
indicated bit lengths.

With $P(x)=\langle p,v(x)\rangle$, define
$$
F(x,b)=1[2P(x)+2b-1>0],\qquad b\in\{0,1\}.
\tag{3}
$$
The separating polynomial inside the brackets has degree at most
$d$ and is never zero because $P(x)$ is integer. The two slices differ
exactly on $S$. For any real separator $H$ with no zeros on a
finite domain, its sign labelling $F=1[H>0]$ is the unique
maximizer of $\sum_y H(y)f(y)$ over $f:Y\to[0,1]$.
If $H$ is a linear combination of the degree-at-most-$d$
monomials, this objective is fixed by the exact AND moments.
Consequently the profile determines $F$ and so determines $S$.
The min-entropy from (1) transfers to the profile without any
assumption on the distribution of the signs outside $S$.

This transport is stronger than a count of arrangement chambers.
A single sampled profile on only one extra input bit encodes
each closed set, and its fibre is a singleton even among
$[0,1]$-valued labels.

## 5. Counting circuits and accounting for the seed

For $s\le D$, there are at most
$$
(s+1)(n+s+3)\bigl(16(n+s+3)^2\bigr)^s
$$
descriptions of circuits on $n+1$ bits with at most $s$ gates,
plus two constants. Since their logarithm is $O(n(s+1))$,
take $s=c_\alpha D$ for small enough $c_\alpha>0$. By the
pointwise probability bound from (1), all those descriptions
together account for probability at most $2^{-\Omega_\alpha(nD)}$.

For fixed $\alpha$, the usual binomial estimates give
$\log_2 D=h_2(\alpha)n+O(\log n)$.
Also $nL\le O(Dn^2/2^d+n)=o(D)$. Thus (1) applies
throughout the stated range. Producing the full exact profile
by enumerating the $2N$ inputs takes polynomial time in $N,D$.
For fixed $0<\alpha<1/2$ one has $N=D^{O_\alpha(1)}$, so this
is polynomial in the seed length. A general lower bound on the
needed support size for a high min-entropy sampler follows because
a sampler using $k$ fair bits has profile min-entropy at most
$k$. Thus the seed length is within a constant depending on
$\alpha$ of this information bound for the guarantee proved here.
The seed is still exponential in $n$ at linear degree, and the
argument does not name a hard profile deterministically.

## 6. A polynomial-time local naming variant

When the list of all $N$ points is expensive to scan, form an
independent set of size $K=\lfloor D/2\rfloor$ by greedily accepting
independent columns from a stream of uniform points. While fewer
than $K$ have been accepted, (2) gives conditional acceptance
probability at least $1/2$. Stop after $4D$ trials and use
the constant separator $H=1$ if too few were accepted. A binomial tail, by coupling
each trial's conditional uniform law with one independent uniform
variable, gives failure $e^{-\Omega(D)}$. In the untruncated
process each next accepted point is uniform on the currently
available points. Hence each particular accepted $K$-set has
probability at most $K!(2/N)^K$. Intersecting with timely completion
only reduces this probability.

Let $L_0=\lceil 3Kn/(2^{d+1}-1)\rceil$. Delete $L_0$ independent
random indices with replacement from the chosen set and pad to
exactly $L_0$ distinct deletions. Draw each index by reducing an
independent uniform $\lceil\log_2 K\rceil$-bit word modulo $K$.
Every index then has probability at least $1/(2K)$. As in the
support argument above, for each outsider in the binary span the
probability that its support is missed is at most
$$
\exp[-L_0(2^{d+1}-1)/(2K)]\le e^{-3n/2}.
$$
There are at most $N$ outsiders, so the failure is
$e^{-\Omega(n)}$. On success the real-span conclusion follows as
before. There is no need to list the supports or test the success.
For this variant assume $L_0<K$, as holds when $d\ge 2\log_2 n$
for sufficiently large $n$.

Use the same integer annihilator basis, but take its combination
with independent uniform coefficients in
$\{0,\ldots,2^{2n}-1\}$. For each fixed outsider there is at least
one coefficient with nonzero multiplier, and conditioning on all
other coefficients gives at most $2^{-2n}$ probability of an
unintended zero. The failure probability is at most $2^{-n}$.
The basis computation uses only the accepted sampled points, and
all integer arithmetic and local evaluations of (3) run in
time polynomial in $n,D$. The degree bound and uniqueness
always hold for the resulting integer polynomial. The recovery
of the selected set from the two slices holds on the event of
no errors. On that event each profile has (unconditional) mass
at most $K!(2/N)^K N^{L_0}$.

In particular for fixed $0<\alpha<1/2$ this variant uses
$O_\alpha(nD)$ random bits and achieves the same
$\Omega_\alpha(D)$ gate lower bound with failure probability
$e^{-\Omega(n)}+e^{-\Omega(D)}+2^{-\Omega_\alpha(nD)}$.
In the sublinear range $2\log_2 n\le d=o(n)$ one has
$\log_2D=o(n)$ and $L_0=o(D)$, so the same conclusion holds
with an absolute gate constant for sufficiently large $n$
along such a sequence. This last variant constructs a compact
integer polynomial and evaluates one label in
$\operatorname{poly}(n,D)$ time. Computing the full exact
moment profile by enumerating $2^{n+1}$ inputs can still
take longer.

## Relation to counting results

Baldi and Vershynin count low-degree polynomial threshold functions
through their associated hyperplane arrangements. Anthony extends
the leading log count to all degrees. His argument uses the same
deletion principle to turn independent column sets into sets with
no extra span columns. In his fixed-proportion degree range,
near-full-rank sampling of a uniform point set is obtained using
Reed–Muller weight bounds. In the scheme above, the rank requirement
is enforced adaptively using (2), and the resulting pointwise
seed-to-basis collision estimate suffices. The leading log count by
itself would not have given this specified efficient sampler.
[Baldi and Vershynin](https://arxiv.org/abs/1803.10868)
· [Anthony, Theorem A and §4.1](https://arxiv.org/html/2610.34378v2)
