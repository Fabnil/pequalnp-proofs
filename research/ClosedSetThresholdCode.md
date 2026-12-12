# Closed sets encoded by threshold signs on the original inputs

The map below assigns a strict threshold function to each closed
independent set of Boolean columns. It uses the original coordinates
and does not require an enumeration of all possible columns. A
consequence is a sampler for unique moment profiles whose random
choices only visit polynomially many points in the dimension of
the moment vector. In particular, for growing sublinear degree, a
full exponential table need never be visited to generate the function.

## 1. A deterministic sign code

Let $v_x\in\{0,1\}^D$ be a finite labelled family with $D\ge1$.
Call $S$ closed if $v_x\in\operatorname{span}_{\mathbb R}(v_i:i\in S)$
holds exactly for $x\in S$.

**Theorem.** For every closed independent $S$, one can produce an
integer vector $w_S$ such that

* all inner products $w_S^T v_x$ are nonzero,
* the sign vector $(\operatorname{sgn}(w_S^Tv_x))_x$ uniquely
  determines $S$ within the family of closed independent sets,
* construction from the columns in $S$ alone takes polynomial time
  in $D$, and each coefficient has $O(D^2\log(D+1))$ bits.

The common anchor in the proof is important. Choosing a different
generic point for each set would invalidate the injectivity argument.

**Construction.** Let $A$ be the matrix with the $k=|S|$ selected
columns and let $G=A^TA$, $\delta=\det G>0$. Use the usual empty
matrix convention $\delta=1$ when $k=0$. Fix once for the whole
family
$$
 M=1+(D+1)!D^{D+1},\quad u=(1,M,\ldots,M^{D-1})^T.
$$
Set $a=G^{-1}A^Tu$ and $p=u-Aa$. Then $A^Tp=0$. For each
outsider $v=v_x$, the linear functional
$$
 z\mapsto\delta v^T(I-AG^{-1}A^T)z
$$
is nonzero because the matrix in parentheses is the orthogonal
projection onto the orthogonal complement of the column space and
$v$ is outside that space. Its coefficient at coordinate $j$
is the integer
$$
 \det\begin{pmatrix}
 G & A^T e_j\\
 v^TA & v^Te_j
 \end{pmatrix}.
$$
This follows by clearing the last row using the first $k$ rows.
All entries have absolute value at most $D$, so each coefficient
has absolute value at most $M-1$ by determinant expansion.
If the value at $u$ were zero, reducing modulo $M$ would give
zero first coefficient. Divide by $M$ and repeat to get all
coefficients zero, a contradiction. Thus $v_x^Tp=0$ exactly on $S$.

For $i\in S$, take $\sigma_i=1$ if $a_i\le0$ and
$\sigma_i=-1$ otherwise. Set
$$
 q=AG^{-1}\sigma,\qquad
 m=1+\sum_j|\delta q_j|,\qquad
 w_S=m\delta p+\delta q.
$$
Both $\delta p$ and $\delta q$ are integer by the adjugate formula.
At a selected point the score is $\delta\sigma_i$. At an outsider,
$\delta p^Tv_x$ is a nonzero integer while
$|\delta q^Tv_x|<m$, so the sign equals that of $p^Tv_x$.
The specified bit bound follows from the bound on $\log M$,
the $D$ powers in $u$, and the determinant bounds on the
adjugate. Determinants and exact solves can be computed in
polynomial bit complexity by fraction-free elimination.

**Injectivity.** Let $s$ denote the signs just constructed. Then
$p$ lies in the closed cone $C_s=\{y:s_xv_x^Ty\ge0\ \forall x\}$.
For every $y\in C_s$,
$$
 (u-p)^T(y-p)=\sum_{i\in S}a_i v_i^Ty\le0
$$
since $a_i s_i\le0$. If another selected set gives the same signs
and projected point $p'$, apply the inequality to $y=p'$
and then its counterpart to $y=p$. Adding gives
$\|p-p'\|^2\le0$. Thus the points agree, and their exact zero
sets agree. This establishes uniqueness. No efficient decoder
from an implicitly represented sign vector is needed.

The geometric interpretation is projection onto a chamber closure.
A related identity counts chambers by the dimension of the face
containing a generic projection in its relative interior. See
[Z. Kabluchko, *An identity for the coefficients of characteristic
polynomials of hyperplane arrangements*](https://arxiv.org/abs/2008.06719).
Here the explicit anchor, signed perturbation, and bit bounds allow
the map to be used on a short list of selected columns.
[ClosedSetThresholdCode.lean](ClosedSetThresholdCode.lean) checks
the normal inequality and injectivity from the stated certificate
conditions, and sign preservation for the integer perturbation.
The matrix construction and its complexity bounds are text proofs.

## 2. Sampling a full basis by visits to small Hamming balls

With the notation of [SeededMomentProfiles.md](SeededMomentProfiles.md),
let $N=2^n$, $1\le d<n$, $D=\sum_{j=0}^d\binom nj$, and take
$v_x$ to be all AND monomials of degree at most $d$ on
$x\in\{0,1\}^n$, including the constant. Write
$$
 L=\left\lceil\frac{3Dn}{2^{d+1}-1}\right\rceil,\qquad
 t=\lceil\log_2 D\rceil.
$$
Suppose $L<D$. The sampler uses
$D(n+t)+Lt$ independent fair bits. It produces a strict
degree-at-most-$d$ threshold polynomial on **$n$ input bits**
in time polynomial in $n,D$. A fixed good event $E$ has
$\Pr(E^c)\le\exp[-(3/2-\ln2)n]$, and for every exact moment
profile $z$ the sampler satisfies
$$
 \Pr(E\ \text{and profile}=z)
 \le 2^{-D\log_2(N/D)+D+nL}.\tag{1}
$$
This controls the subdistribution restricted to $E$. No claim
of unconditional min-entropy is made from (1).

After $r<D$ independent columns have been selected over
$\mathbb F_2$, sample a uniform center $c$ using $n$ bits.
List the points in its radius-$d$ Hamming ball by enumerating
flips of at most $d$ coordinates. Of the $D$ columns there,
at least $D-r$ lie outside the current span. Indeed the
ball is a basis, by the triangular matrix on the zero-centered
ball and the invertible translation of the polynomial space.
Choose a usable point with the next $t$ bits reduced modulo
the number of usable points. Conditioned on the center and
history, each usable point has probability at most $2/(D-r)$.
Each possible point belongs to exactly $D$ balls. Its
conditional probability given the history alone is therefore
at most $2D/(N(D-r))$. Multiplication over $r$ and summing
over the at most $D!$ orders gives probability at most
$(2D/N)^D$ for each full unordered basis $R$.

Independently mark $L$ indices of $R$ with replacement,
using $t$ bits modulo $D$ per mark. Pad the marked set
deterministically to exactly $L$ distinct indices, then
delete them. Each outsider has a unique binary representation
in $R$ with support at least $2^{d+1}-1$ by the minimum
dependence bound for the moment columns. Each draw hits any
particular index with probability at least $1/(2D)$.
So the probability that some outsider support is missed is at
most $N\exp(-L(2^{d+1}-1)/(2D))$. Take $E$ to be the event
that all supports were hit, which gives the claimed bound.
On $E$ the surviving $S$ is binary independent and adding any
outsider, including one of the deleted points, keeps it independent.
An odd full-rank minor proves the same over the reals, so $S$
is closed.

Run the construction of Section 1 even if $E$ fails. Use the
integer polynomial with coefficient vector $2w_S+e_{\varnothing}$,
adding one to twice the score to break any unintended ties.
It has no zero on any input. On $E$ this changes no sign.
Every generated sign labelling, written as a zero-one table, is the
unique representative of its exact degree-at-most-$d$ AND moments
among $[0,1]$-valued tables by strict linear maximization. On $E$
the profile therefore determines $S$ by Section 1. Each $S$
has at most $N^L$ possible parent bases. This proves (1).

For $2\log_2 n\le d=o(n)$ we have $nL=o(nD)$ and
$\log_2 D=o(n)$. Hence the seed length is $(1+o(1))nD$
and the exponent of (1) is $-(1-o(1))nD$. In this range,
except with probability $e^{-\Omega(n)}+2^{-\Omega(nD)}$,
the sampled table requires
$$
 \Omega\left(\frac{nD}{\log_2 D}\right)
$$
gates in the full two-input Boolean basis, without any depth or
fan-out bound. Indeed, for $s\le nD$, circuits with $s$ or
fewer gates have at most
$(s+1)(n+s+2)(16(n+s+2)^2)^s$ descriptions, with logarithm
$O((s+1)\log D)$ since $D\ge n+1$. Apply (1) to these
profiles with a small enough absolute constant in the gate count
and add the probability of $E^c$. At fixed
$d=\lfloor\alpha n\rfloor$ with $0<\alpha<1/2$, the same
calculation gives $\Omega_\alpha(D)$ gates.

This procedure evaluates individual labels in polynomial time in
$n,D$. Generating the full moment vector by enumeration still
visits $2^n$ inputs. The gate bound holds with high probability. Finding a deterministic
hard instance remains open.

## 3. Full-table variant

If scanning all $N$ inputs is affordable, use the scan and
deterministic hitting-set deletion in
[SeededMomentProfiles.md](SeededMomentProfiles.md), then apply
Section 1 on the original $n$ bits. There is no failure event.
With $L'=\lceil D(n+1)/(2^{d+1}-1)\rceil<D$, the seed uses
$nD$ bits, and the unconditional profile min-entropy is at least
$D\log_2(N/D)-D-nL'$. This follows from the same preimage
count, since the greedy deletion leaves at most
$N\exp[-L'(2^{d+1}-1)/D]<1$ unhit supports.

## 4. Extending the local sampler down to degree two

A stronger support bound for the sampled basis removes the lower
cutoff on $d$ in Section 2. In particular it applies at
$d=\lceil\log_2 n\rceil$, the order in the exact-moments question.

**Theorem.** Let $2\le d=o(n)$ along any sequence. Put
$$
 \eta=2^{-20},\quad K=\lfloor\eta n^2\rfloor,\quad
 L_* = \lceil 3Dn/K\rceil,\quad t=\lceil\log_2D\rceil .
$$
For sufficiently large $n$, use the sampler of Section 2 with
$L_*$ in place of $L$. There is an event $E_*$ of probability
at least $1-e^{-\Omega(n)}$ such that every profile $z$ satisfies
$$
 \Pr(E_*\ \text{and profile}=z)
 \le 2^{-D\log_2(N/D)+D+nL_*}
 = 2^{-D\log_2(N/D)+O(D)}.\tag{2}
$$
Thus the min-entropy on conditioning on $E_*$ is at least
$D\log_2(N/D)-O(D)$, within $O(D)$ of the logarithm of the
arrangement upper bound for degree-$d$ threshold functions.
Indeed $Q=2\sum_{j=0}^{D-1}\binom{N-1}j\le2D(eN/D)^D$ once
$D\le N/2$. The seed length is $D(n+t)+L_*t=(1+o(1))nD$.
All other conclusions of Section 2, including the gate bound
$\Omega(nD/\log_2 D)$ with high probability, hold throughout
this larger range. At degree two this produces, in polynomial
time in $n$, a polynomial threshold function with circuit size
$\Omega(n^3/\log n)$ with high probability. At
$d=\lceil\log_2 n\rceil$, the gate bound is
$\Omega(nD/(\log n)^2)$. It remains far below an exponential
bound of order $2^n/n$ at that degree.

**Proof.** We show that with probability $1-2^{-\Omega(n)}$
over the choices of the basis $R$, no outsider is the binary
sum of at most $K$ of its columns. Here and below, a sum
representing an outsider refers to the evaluation columns. The
minimum dependence bound in Section 2 forces every such sum to
use at least $2^{d+1}-1\ge7$ terms. We have
$\log_2D=o(n)$ and $K<D$.

Fix an outsider candidate $x$ and a set of $k$ draw positions.
Start by replacing the draws at these positions with independent
uniform points, temporarily ignoring the basis constraints.
Translate every such point by XOR with $x$. Because translation
acts invertibly on the degree-at-most-$d$ monomial space, a sum
representing $v_x$ now represents $v_0$. Put the translated
points into an $n$-by-$k$ binary matrix. Its rows are independent
uniform vectors under this comparison law. Any representation of
$v_0$ forces all nonconstant monomial row sums through degree
$d$ to vanish modulo two. In particular the rows are pairwise
orthogonal and each is orthogonal to itself. The implication
from the constant, linear and quadratic moment equations to
self-orthogonality and rank at most half the length is checked
in [Lean](ClosedSetThresholdCode.lean) by
`quadratic_moment_rank`. Write $P_k$ for
the probability of these necessary monomial constraints under the
comparison law.

For specified values at the chosen positions the actual sampling
probability is at most the uniform probability times
$$
 B_k=\frac{(2D)^k}{k!}\le(2eD/k)^k .
$$
In fact the factor at step $r$ is at most $2D/(D-r)$, even
given the entire previous history. Iterating conditional expectation
over the specified positions multiplies these bounds, and the
$k$ distinct denominators have product at least $k!$. Thus
a union bound on the probability of a short representation is
$$
 2^n\sum_{7\le k\le K}\binom Dk B_k P_k .\tag{3}
$$
Allowing the candidate $x$ to equal a sampled point in this
upper bound is harmless. The lower cutoff of seven was justified
for the actual outsider event before taking the union.

**Short sums.** For $k\le n/4$, self-orthogonality forces the
row space into a subspace of dimension $r=\lfloor k/2\rfloor$.
There are at most $2^{kr}$ such subspaces by counting ordered
spanning lists. Hence
$$
 P_k\le 2^{kr-(k-r)n}\le2^{-3kn/8}.
$$
Using $\binom Dk B_k\le(2D^2)^k$ and
$\log_2(2D^2)\le n/16$ for large $n$, this part of (3)
is at most $\sum_{k\ge7}2^{n-5kn/16}=2^{-\Omega(n)}$.

**Longer sums at degree two.** Suppose $n/4\le k\le K$. Expose
$b=\lfloor n/8\rfloor$ rows. If their rank is at most
$a=\lfloor b/2\rfloor$, the probability is at most
$2^{ka-(k-a)b}\le 2^{-b(k-b)/2}$, by the same subspace count.
Otherwise the remaining rows must lie in a subspace of codimension
at least $b/2$, costing at most $2^{-b(n-b)/2}$. These bounds
give $P_k\le 2^{-n^2/200}$ for large $n$. For $d=2$,
$D\le n^2$ and
$$
 \log_2\left(\binom Dk B_k\right)
 \le k(4+2\log_2(n^2/k))
 \le \eta n^2(4+2\log_2(1/\eta))< n^2/10000.
$$
The middle bound uses monotonicity on $(0,n^2]$.
The contribution to (3) is at most
$K 2^{n+n^2/10000-n^2/200}$.

**Longer sums at degree at least three.** Again
$n/4\le k\le K$. Expose $m=\lfloor n/2\rfloor$ rows and
form the evaluation matrix of all square-free monomials of
degree at most two in these rows, including the constant.
For the monomial constraints to hold, each remaining row must
be orthogonal to every row of this new matrix. This uses mixed
monomials of degree at most three.

A subspace of dimension at most $k/2$ contains the quadratic
evaluation columns of at most $2^{m/2}$ of the $2^m$ points.
To see this, let $U$ be the set of those points. If $U$
realizes every binary pattern on some $s=\lceil m/16\rceil$
coordinates, projecting onto the monomials in these coordinates
gives rank at least $1+s+\binom{s}{2}>\eta n^2/2$, a contradiction.
Thus $|U|\le\sum_{j<s}\binom mj$ by the shattering bound.
For completeness, every family has at least as many shattered
sets as members. Split it by the last bit into two projected
families. Shattered sets of their union remain shattered, and
those of the intersection stay shattered with the last bit
adjoined. Induction from zero coordinates proves the bound.
Finally $\sum_{j<s}\binom mj\le 8^{m/16}(1+1/8)^m\le2^{m/2}$.

If the quadratic evaluation matrix has rank at most
$r=\lfloor k/2\rfloor$, some $r$ columns span the others.
Condition on the points in such a candidate list. The remaining
independent columns each lie in its span with probability at
most $2^{-m/2}$ by the preceding bound. Summing over lists
costs at most $2^k$, so the low-rank case has probability
at most $2^{k-mk/4}$. Otherwise the orthogonality conditions
on the remaining rows cost at most $2^{-(n-m)k/2}$.
Therefore $P_k\le2^{-nk/20}$ for sufficiently large $n$.
Now $\log_2(2D^2)\le n/40$ eventually, so this part of
(3) is at most $\sum_{k\ge n/4} 2^{n-nk/40}=2^{-\Omega(n^2)}$.

Combining the cases proves the short-representation estimate.
Conditioned on any basis without a short representation, the
independent marks miss some outsider support with probability
at most $N\exp(-L_* K/(2D))\le e^{-(3/2-\ln2)n}$.
Let $E_*$ require a basis with no short representation and
successful hitting. The preimage count of Section 2 then
gives (2), using $nL_*=O(D)$. The sampler need never test
either event. All probabilistic and asymptotic statements in
this section are text proofs.
