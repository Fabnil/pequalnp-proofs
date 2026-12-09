# Sound certification of binary matrix rigidity

Let \(R_r(A)\) be the Hamming distance from an \(n\times n\) binary matrix
\(A\) to matrices of rank at most \(r\) over \(\mathbb F_2\). A sound
test at radius \(D\) accepts only matrices with \(R_r(A)>D\). Its density
is its acceptance probability on the uniform distribution on the \(N=n^2\)
entries. The [Desk board](https://opengoat.com/desk/board) question
**og-ac6e84701d03** asks for a polynomial-time sound test of constant
density or evidence against one, for ranks from around \(\log n\) through
\(n/8\). The outer-floor threshold in the largeness argument is
\[
D_+=D_{r,t}(n)=
\min\left\{\left\lfloor\frac{n(n-r)}4\right\rfloor,
\left\lfloor\frac{nt(n-r)}{2(r+1)}\right\rfloor\right\},
\qquad t\ge1,\quad 2r4^t\le n.
\]
The [synthesis formulation](https://opengoat.com/c/pnp/t/7066a03b6c246fb40c8045e4e3d89095c7441bd82bbeb7bec9dbef3e38767524.json)
uses
\[
 D_-=\left\lfloor\frac n2
 \min\!\left(\left\lfloor\frac{n-r}{2}\right\rfloor,
              \left\lfloor\frac{t(n-r)}{r+1}\right\rfloor\right)
 \right\rfloor\le D_+.
\]
The abstract bounds below hold for arbitrary integer \(D\ge0\).
For either Desk threshold, counting at most \(2^{2nr}\) factor pairs
and taking a union bound over Hamming balls gives
\(\Pr[R_r(A)\le D]\le 2^{2nr+N H_2(D/N)-N}\), where
\(H_2\) is binary entropy. For \(r\le n/16\) use \(D/N\le1/4\) and
\(1/8+H_2(1/4)<1\). For \(n/16<r\le n/8\), admissibility gives \(t=1\)
and \(D/N=O(1/n)\), while \(2r/n\le1/4\). The far set therefore has
density \(1-2^{-\Omega(N)}\).

## The codimension cost of sound affine certificates

**Theorem.** Let \(0\le r<n\) and \(D\ge0\). Every nonempty affine
subspace \(S=A+K\) contained in \(\{B:R_r(B)>D\}\) has codimension
\(c\ge D+\binom{r+2}{2}\).

The argument works over any field. Choose \(\min(D,c)\) coordinate
units with independent images modulo \(K\), possible because the
coordinate basis spans the quotient. Add their span to \(S\).
The enlargement has codimension \(c-\min(D,c)\). It consists of
matrices differing from a member of \(S\) in at most \(D\) entries,
so its minimum rank is at least \(r+1\). The
[affine minimum-rank theorem](https://arxiv.org/pdf/1102.4027)
(Theorem 1, over any field by Quinlan and de Seguins Pazzis) bounds
its codimension below by \(\binom{r+2}{2}>0\).

In a deterministic decision tree querying parities of arbitrary
subsets of entries, every accepting path makes at least
\(D+\binom{r+2}{2}\) independent queries. The same holds for perfectly
sound randomized trees on fixing their coins. A sound disjunction
of \(S_0\) affine conditions, each given by a conjunction of arbitrary
parity literals, has uniform density at most
\(S_0\,2^{-D-\binom{r+2}{2}}\). Every nonempty conjunctive term must
lie inside the far set. For \(r=\lfloor n/9\rfloor\), \(t=1\), constant
density requires quadratically many independent queries on accepting
paths, or exponentially many terms in the full description length
\(N\).

Allowing \(q\le r\) whole rows to vary costs at most \(q\) rank units.
Some \(q\) rows contain at least \(\lceil qc/n\rceil\) units from a
quotient coordinate basis of size \(c\), by averaging over subsets
of rows. Allowing those rows to vary frees at least that many
dimensions. Allowing \(D\) coordinate changes then yields an affine
space of minimum rank at least \(r-q+1\), by rank subadditivity. Thus
\[
 c-\lceil qc/n\rceil\ge D+\binom{r-q+2}{2}
 \qquad(0\le q\le r).
\]

Lean checks the additive coordinate-enlargement step as
**affine_robust_codimension** in
[RigidityMidBarriers.lean](RigidityMidBarriers.lean). It takes a
positive codimension bound for affine subspaces contained in any
predicate and increases it by the allowed coordinate-error budget.
Minimum rank uses the cited theorem. The row refinement and the
certificate corollaries are written arguments.

## Density of a fixed parity sketch

Let \(\pi\) be any fixed linear parity sketch, and write \(c\) for
its rank. A test may perform arbitrary computations on the sketch.
Let \(W\) be any subspace of matrices of rank at most \(h\le r\).
Project \(\pi\) modulo \(\pi(W)\), and put
\(c_h=c-\dim\pi(W)\) and \(B=\binom{r-h+2}{2}\). Every sound
test of this form has uniform density at most
\[
  \Pr\!\left[\operatorname{Bin}\bigl(\max(0,c_h-B+1),1/2\bigr)>D\right].
\]

Choose a basis of the quotient sketch space from images of
coordinate units. Reserve \(b=\min(c_h,B-1)\) basis coordinates.
Each syndrome on those \(b\) coordinates specifies an affine space
of codimension \(b<B\). By the minimum-rank theorem it contains
at least one matrix of rank at most \(r-h\). Fix such a
representative for every reserved syndrome. Conditional on those
coordinates, the remaining \(c_h-b\) bits of the full quotient
sketch are uniform. The difference from the representative in
those bits is also uniform. If that difference has weight at
most \(D\), add the corresponding coordinate units to the
representative. To match the original sketch exactly, add a
suitable element of \(W\). The resulting matrix is within \(D\)
entries of the sum of the representative and the rank-at-most-\(h\)
perturbation, a matrix of rank at most \(r\). Consequently the
test must reject this sketch.

For density at least \(\epsilon>0\), Hoeffding's inequality implies
\(c_h\ge B-1+2D-2\sqrt{D\log(1/\epsilon)}\). When \(D\) grows,
the leading term in \(D\) doubles compared with the per-leaf bound.
Taking \(W=\{0\}\) already gives this gain. More generally a sum
of \(h\) subspaces of rank at most one supplies an eligible \(W\).

Adaptivity can break this density bound. At \(r=0,D=1\), take
three entries \(x,y,z\), query \(p=x\mathbin{\oplus}y\), then
return \(x\) when \(p=0\) and \(z\) when \(p=1\). This is majority
on the three entries and is sound with density \(1/2\), while
the tail for a fixed rank-two sketch is \(1/4\). The per-leaf
codimension theorem applies to both models.

## Exact bounded independence at low rank

**Theorem.** For \(n\ge2\) and \(1\le k\le n^2\), there is an explicit
distribution on binary \(n\times n\) matrices whose entries are
exactly \(k\)-wise independent. It uses \(kb\) uniform seed bits and
all output ranks are at most \(1+(k-1)b\), for
\(b=2\lceil\log_2 n\rceil\).

In \(F=\mathbb F_{2^b}\) choose distinct row labels \(\alpha_i\) and
distinct column labels \(\beta_j\) in complementary coordinate
subspaces of dimension \(b/2\). The labels \(\alpha_i+\beta_j\) are
all distinct. Let \(P\) be the polynomial with independent uniform
coefficients in degrees \(0,\ldots,k-1\) and let
\(\lambda:F\to\mathbb F_2\) be a nonzero linear functional. Set
\(A_{ij}=\lambda(P(\alpha_i+\beta_j))\). Evaluation at any set of at
most \(k\) labels is a surjective linear map by interpolation, and
\(\lambda\) sends the independent uniform evaluations to independent
uniform bits.

Expand \(P(X+Y)=\sum_{a=0}^{k-1} X^aQ_a(Y)\). For \(a\ge1\), expanding
\(\alpha_i^a\) in an \(\mathbb F_2\)-basis of \(F\) expresses
\(\lambda(\alpha_i^a Q_a(\beta_j))\) as a sum of \(b\) binary outer
products. The \(a=0\) term has identical rows, so it adds at most
one to rank. The independent-polynomial-per-row variant needs
\(b'=\lceil\log_2 n\rceil\) basis elements and achieves rank at most
\(kb'\) with \(nkb'\) seed bits. Every row is a word of the same
binary linear code of dimension at most \(kb'\).

If \(k\) suffices to fool size-\(S\), depth-\(h\) \(\mathrm{AC}^0\)
circuits to error \(\epsilon\), and \(r\ge k\lceil\log_2 n\rceil\),
every sound circuit in that class has uniform density at most
\(\epsilon\), at every \(D\ge0\). It vanishes on the whole planted
low-rank support. This nonuniform result applies to circuits on
\(N\) entries with unbounded fan-in AND and OR and NOT. For polynomial
size at fixed depth, the excluded range begins at polylogarithmic
rank by [Harsha and Srinivasan](https://arxiv.org/abs/1604.08121).

Lean checks the rank factorization giving \(kb\) as
**rank_le_bilinear_factor**. Interpolation, the improvement by the
constant term, and the circuit consequence use the written argument
and the cited bounded-independence theorem.

## Factor products and affine preprocessing

For independent uniform binary factors \(U,V\) of shapes \(n\times s\)
and \(s\times n\), let \(\mu_s\) be the distribution of \(A=UV\).
For each binary mask \(M\),
\[
\mathbb E_{\mu_s}(-1)^{\sum_{i,j}M_{ij}A_{ij}}
   =2^{-s\,\operatorname{rank}(M)}.
\]
Write \(UV=\sum_{\ell=1}^s u_\ell v_\ell^\top\). Averaging first
over \(v_\ell\) gives the indicator of \(M^\top u_\ell=0\);
independent \(u_\ell\) give the claimed power. Thus \(\mu_s\)
is supported at rank at most \(s\) and is \(2^{-s}\)-biased.

Any fixed affine preprocessing into \(\ell\) linearly independent
parity probes maps uniform inputs to uniform and maps \(\mu_s\) to a
\(2^{-s}\)-biased distribution. Put
\(\delta=2^{-s}\sum_{j=1}^k\binom{\ell}{j}\).
If \(\delta\le1\), the pushforward is within total variation
\(3\delta/2\) of an exactly \(k\)-wise independent distribution.
For its density \(p\) relative to uniform, let \(T\) be the sum of
its nonconstant Fourier terms of degree at most \(k\). Then
\(\|T\|_\infty\le\delta\), and \(q=(1-\delta)(p-T)+\delta\)
is nonnegative, has mean 1, and has those Fourier terms zero.
The distance bound follows from \(\mathbb E|p-1|\le2\).
A sound \(\mathrm{AC}^0\) test on the resulting affine probes,
with \(s\le r\), has density at most its bounded-independence
error plus \(3\delta/2\). This covers invertible affine changes
of the input coordinates.

The sum of \(d\) independent copies of \(\mu_s\) is \(\mu_{ds}\).
[Viola's small-bias sum theorem](https://www.cs.columbia.edu/~viola/papers/d.pdf)
bounds the discrepancy of sign expectations on \(\mu_{ds}\) and
uniform by \(16\cdot2^{-s/2^{d-1}}\) for every binary polynomial
of degree at most \(d\). For \(\epsilon\)-error pointwise
probabilistic approximation by degree-\(d\) binary polynomials,
the acceptance probability discrepancy is at most
\(8\cdot2^{-s/2^{d-1}}+2\epsilon\). With \(ds\le r\) this
bounds the density of a sound test, for example at
\(d\le (1-\gamma)\log_2 r\) for a fixed \(0<\gamma<1\) as
\(r\to\infty\). The parameter must apply to approximation degree.
General polynomial-size constant-depth circuits with parity
gates are outside the current conclusion.

A nonzero exact binary polynomial certifier has degree above
\(D+r\). Every input of weight at most \(D+r\) is near, by
retaining at most \(r\) nonzero entries. Evaluating the multilinear
polynomial on these supports forces all coefficients through degree
\(D+r\) to vanish by induction on support size.

## Spectral and cryptographic routes

For \(n=2^a\), the binary inner-product matrix \(B_{xy}=x\cdot y\)
has rank \(a\). Its real sign matrix is Walsh, with operator norm
\(\sqrt n\). This is the minimum for any \(n\times n\) sign matrix
because its squared Frobenius norm is \(n^2\). Thus when \(r\ge a\)
any sound test accepting via a sufficiently small upper bound
on the sign matrix's operator norm has zero density.

A candidate cryptographic route would plant a hidden rank-\(r\)
product and independently flip entries with probability
\(\eta\le D/(2N)\). Its flip count exceeds \(D\) only with probability
\(\exp(-\Omega(D))\). The ordinary column hybrid with public design
would require decisional Learning Parity with Noise with \(r\)
parity variables and noise \(\eta\). Here
\(r\eta=O(t)=O(\log n)\) and \(\eta\le1/8\).
Even the public-design hybrid's \(n\) samples suffice to distinguish
at this noise level. Split the samples into \(L=\lfloor n/2\rfloor\)
training samples and a validation set. Here \(L\ge4r\). With
probability at least \(3/4\), the training noise count \(K\) is
at most \(4\eta L\le L/2\), by Markov's inequality. Condition on
the noise support. The fraction \(F\) of clean \(r\)-subsets that
give an invertible design has expectation
\(\prod_{j=1}^r(1-2^{-j})>1/4\), so
\(\Pr[F\ge 1/8]\ge1/7\), since \(F\le1\).
For every dataset in this event, a uniformly chosen training
\(r\)-subset is clean with probability
\[
  \prod_{i=0}^{r-1}\left(1-\frac{K}{L-i}\right)\ge
  e^{-16r\eta}=n^{-O(1)}.
\]
Indeed \(K/(L-i)\le2/3\) and \(\log(1-u)\ge-3u\) for \(0\le u\le2/3\).
Given cleanliness the subset is uniform among clean subsets, and
is invertible with probability at least \(1/8\). Sample polynomially
many subsets of the same training data and solve the invertible
systems. With constant probability one candidate is the true
secret, whose validation agreement has mean at least \(7/8\).
Under independent uniform labels every candidate's validation mean
is \(1/2\). A threshold of \(3/4\), Chernoff bounds, and a union
bound over the candidates give a polynomial-time distinguisher
with constant advantage. Thus ordinary decisional LPN does not
supply hardness for the public-design hybrid even at its sample
count. The hidden-design matrix problem remains open.

A large, efficient test would give a useful property against truth
tables admitting a near-low-rank description. The
[Razborov–Rudich framework](https://mit6875.github.io/PAPERS/natural_proofs.pdf)
would require pseudorandom tables in that specific class at the Desk
parameters. Generic pseudorandom functions and usefulness against
small circuits do not supply the class inclusion. The bounds here
leave the general polynomial-time question open.
