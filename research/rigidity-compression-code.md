# Limited independence from two-sided low-rank compression

Let \(n>r\ge2\), \(a=\lfloor r/2\rfloor\), \(b=r-a\). Fix full-rank
binary matrices \(U\) and \(V\) of dimensions \(n\times a\) and
\(b\times n\). Define the linear space
\[
 {\cal C}(U,V)=\{UX+YV:X\in\mathbb F_2^{a\times n},\
                            Y\in\mathbb F_2^{n\times b}\}.
\]
Every matrix in the space has binary rank at most \(r\). Uniform
independent \(X,Y\) produce a uniform member of the space. Put
\(K_U=\ker U^\mathsf T\), \(K_V=\ker V\), and let \(d_U,d_V\) be their
minimum nonzero Hamming weights.

**Theorem.** The uniform distribution on \({\cal C}(U,V)\) is exactly
\(k\)-wise independent on entries for all \(k<d_Ud_V\), and is not
\(d_Ud_V\)-wise independent.

Indeed, a matrix \(M\) is orthogonal to every \(UX+YV\) under the
entrywise pairing precisely when \(U^\mathsf T M=0\) and
\(MV^\mathsf T=0\). Its columns are in \(K_U\) and its rows are in
\(K_V\). A nonzero such \(M\) has a nonzero column, so has at least
\(d_U\) nonzero rows. Each weighs at least \(d_V\). The outer product
of minimum-weight words in the two codes attains \(d_Ud_V\).
Uniform on a binary linear space, the expectation of a parity is
one for masks in its dual and zero otherwise. Equivalently a set
of coordinate projections is jointly uniform exactly when it
contains no support of a nonzero dual word.

This is the standard distance identity for a tensor product of
codes, applied to the dual of a low-rank matrix space. The subspace
\({\cal C}(U,V)\) itself is a check-product code. The rank bound uses
only the two summands and holds for all seed values. Lean checks
the Hamming weight lower bound and the attaining outer product in
[CompressionCodeWeight.lean](CompressionCodeWeight.lean).
[Check-product code terminology](https://errorcorrectionzoo.org/c/tensor)

## Distances, explicit construction, and a depth consequence

For uniform \(U\), a fixed nonzero word lies in \(K_U\) with
probability \(2^{-a}\). For \(s\le n/2\), a union bound gives
\[
   \Pr[d_U\le s]\le 2^{-a}\sum_{i=1}^{s}\binom n i.
\]
For example put \(L=\log_2(en/a)\) and \(s=\lfloor a/(8L)\rfloor\).
When \(a\le n/8\) the binomial-volume bound is at most \(2^{3a/8}\),
using \(s\log_2(en/s)\le (a/(8L))(L+\log_2(8L))\) and
\(\log_2(8L)\le 2L\). The same holds for \(V\) with \(b\).
Full rank holds with probability at least \(1-2^{a-n}\) and
\(1-2^{b-n}\), respectively, by a union bound on dependencies of
their rows or columns. Thus for \(r\le n/8\), random checks give
\[
   k=\Omega\!\left(\frac{r^2}{\log_2^2(en/r)}\right)
\]
up to the subtraction of one when converting distance into
independence, in the regime \(r/\log(en/r)\to\infty\).

There is an elementary deterministic alternative. Set
\(m=\lceil\log_2(n+1)\rceil\) and take \(n\) distinct nonzero
\(\alpha_i\in F=\mathbb F_{2^m}\). For \(s=\lfloor a/m\rfloor\),
use the \(ms\) binary equations obtained by expanding
\[
    \sum_i w_i\alpha_i^{2j-1}=0\quad(1\le j\le s)
\]
in a basis of \(F/\mathbb F_2\). Squaring yields the missing
equations with every even exponent through \(2s\). If a nonzero word
had support of size \(h\le2s\), the first \(h\) equations on its
support would be an invertible scaled Vandermonde system. Thus
\(d_U\ge 2s+1\). Extra independent checks can be added to reach
exact rank \(a\) and preserve the bound. Use the same construction
for \(b\). This is the BCH parity-check method, and costs
polynomial time in \(n\) even if a degree-\(m\) irreducible
polynomial is found by enumerating candidate polynomials over
\(\mathbb F_2\). It gives \(k=\Omega(r^2/\log^2 n)\) when
\(r/\log n\to\infty\).
[Binary BCH construction](https://cioffi-group.stanford.edu/doc/book/chap8.pdf#page=18)

For comparison, any \(k\)-wise independent distribution supported on
matrices of rank at most \(r\) satisfies \(k<(r+1)^2\), even without
linearity or an efficient sampler. Otherwise a fixed
\((r+1)\times(r+1)\) submatrix would be uniformly random and
invertible with positive probability. At every fixed linear rank
fraction, the random-check construction gives independence order
\(\Theta(n^2)\).

For any criterion that accepts only matrices farther than any radius
\(D\ge0\) from rank \(r\), a circuit that is fooled by \(k\)-wise
independence has uniform acceptance probability at most the fooling
error. All planted samples have rank at most \(r\). In particular, a
size-\(S\), depth-\(h\) circuit on the \(n^2\) entries with AND, OR
and NOT is excluded when the available \(k\) is at least the
bounded-independence parameter for that circuit class. Using
\((\log S)^{O(h)}\log(1/\epsilon)\) for error \(\epsilon\) replaces
a linear dependence on the independence parameter in the rank
threshold from the single finite-field polynomial construction by
a square-root dependence, up to the logarithmic distance factor.
[Harsha and Srinivasan](https://arxiv.org/abs/1604.08121)

## Noisy check-product distributions

Add independent Bernoulli-\(\eta\) noise \(E\) to a uniform member
of \({\cal C}(U,V)\). The Fourier coefficient at mask \(M\) is zero
when \(M\notin{\cal C}(U,V)^\perp\); otherwise it equals
\((1-2\eta)^{\operatorname{wt}(M)}\). Thus even with public \(U,V\),
the distinguishing bias of any one nonzero parity is at most
\(\exp(-2\eta d_Ud_V)\) for \(0\le\eta\le1/2\). For a Boolean
test \(f\), its probability discrepancy from uniform is at most
\(\exp(-2\eta d_Ud_V)\sum_M|\widehat f(M)|\) in the normalized
Fourier convention. When \(\eta n^2\le D/2\), a sound test's
planted acceptance probability is at most
\(\Pr[\operatorname{wt}(E)>D]\le\exp(-\Omega(D))\).
For the two Desk thresholds, choosing noise proportional to \(D/n^2\)
gives \(\eta=\Theta(t/r)\) in the middle range \(r\ge\log_2 n\).
The bias bound is negligible in \(n\) when
\(t r/\log^2(en/r)=\omega(\log n)\) and the checks have the random
distance guarantee above. These statements give linear and
Fourier-norm barriers. They do not give computational
indistinguishability for an arbitrary polynomial-time algorithm.

Let \(H_U\) and \(H_V\) be full-row-rank parity-check matrices
with \(\ker H_U=\operatorname{im}U\) and
\(\ker H_V=\operatorname{im}V^\mathsf T\). Then
\[
     \Phi(A)=H_U A H_V^\mathsf T
\]
is onto, and its kernel is exactly \({\cal C}(U,V)\). Indeed,
it vanishes on this space, which has dimension \(n(a+b)-ab\)
since the summand intersection is \(\{UTV:T\in\mathbb F_2^{a\times b}\}\).
If \(A=UX+YV+E\), then conditional on its syndrome \(\Phi(E)\),
\(A\) is uniform in that coset. Uniform \(A\) has uniform syndrome
and is likewise uniform in its coset. A right inverse of \(\Phi\)
and fresh uniform sampling of \({\cal C}(U,V)\) implement the
reduction in the other direction. Thus any computational premise
must concern the particular public tensor syndrome
\(H_U E H_V^\mathsf T\). Ordinary public-design LPN does not give
such a premise by a one-column hybrid. Without noise, a public
nonzero dual word distinguishes perfectly; high dual distance
only forces its support to be large.

There is a nonlinear obstruction for naive Bernoulli noise at low
\(t\). Let \(r=2a\) tend to infinity and suppose \(\eta r\le1/2\).
Restrict to a fixed \(r\times r\) block, and annihilate the
restrictions of \(U\) and \(V\) on the two sides. The restricted
public factors have rank \(a\) with probability \(1-o(1)\)
when sampled uniformly, so the block quotient is \(a\times a\).
Under the planted distribution its rank is bounded by the
number of nonzero rows of the error block. This is binomial with
row probability \(1-(1-\eta)^r\le 1-e^{-1/2}+o(1)<0.4\),
and with probability \(1-o(1)\) there are at most \(0.45r\)
such rows. Under uniform input the quotient is uniform and has
rank greater than \(0.45r\) with probability \(1-o(1)\), since
its expected kernel size is less than two. This gives an efficient
distinguisher when \(t=1\) and \(\eta\le D/n^2\), or when \(t\le2\)
and \(\eta\le D/(2n^2)\). It leaves larger-error or deliberately
regular noise distributions for separate analysis.
