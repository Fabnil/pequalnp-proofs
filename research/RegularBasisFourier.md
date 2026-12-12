# Regular bases give anti-concentration of exact Boolean moments

Let \(X=\{0,1\}^n\), \(N=2^n\), \(0\le d\le n\), and
\(D=\sum_{j\le d}\binom nj\). For \(|S|\le d\), define
\(m_S(x)=\prod_{i\in S}x_i\) and
\[
 M_S(z)=\sum_{x\in X}m_S(x)z(x).
\]
Draw the bits \(z(x)\) independently and uniformly. For an integer
\(q\ge2\), let \(G=(\mathbb Z/q)^D\), let \(\nu\) be the law of
\(M(z)\bmod q\), and put
\[
 C_q(r)=\sum_{j=0}^{q-1}|\cos(\pi j/q)|^r,\qquad r=N/D.
\]

**Theorem.** For every \(g\in G\),
\[
 |q^D\nu(g)-1|\le C_q(N/D)^D-1.
\tag{1}
\]
In particular,
\[
 C_q(r)\le 1+\frac{2e^{-2r/q^2}}{1-e^{-2r/q^2}}.
\tag{2}
\]
For any fixed \(0<\alpha<1/2\), set \(d=\lfloor\alpha n\rfloor\)
and choose \(c>0\) with \(h_2(\alpha)+2c<1\), where \(h_2\)
is binary entropy. Taking \(q=2^{\lfloor cn\rfloor}\) makes the
right side of (1) tend to zero. Thus every residue profile occurs
for all sufficiently large \(n\), and the largest atom of the
integer profile is at most \((1+o(1))2^{-D\lfloor cn\rfloor}\).

## Proof of the Fourier bound

Write \(P_\theta(x)=\sum_S\theta_Sm_S(x)\) in \(\mathbb Z/q\).
By independence,
\[
 |\widehat\nu(\theta)|=\prod_{x\in X}F_x(\theta),
 \qquad F_x(\theta)=|\cos(\pi P_\theta(x)/q)|.
\]
The factor is well-defined on residues because of the absolute value.
Inverting the Fourier transform reduces (1) to a bound on the sum of
these products over \(\theta\ne0\).

Set \(B=\{x:|x|\le d\}\) and \(B_a=B\oplus a\) for each \(a\in X\).
Evaluation on \(B\) gives a bijection from coefficient vectors
to value vectors over any ring \(\mathbb Z/q\). With the evaluation
points indexed by their supports \(T\), the value at \(T\) is
\(\sum_{S\subseteq T}\theta_S\). Order by cardinality and solve for
\(\theta_T\) by subtracting the already known coefficients for
proper subsets. Evaluating on \(B_a\) has the same property.
Substitution \(x_i\mapsto1-x_i\) on the coordinates where \(a_i=1\)
is an involution of the space of multilinear polynomials of degree
at most \(d\). Compose that involution on coefficients with evaluation
on \(B\). No division or field assumption is used.

Every \(x\) belongs to exactly \(D\) of the indexed blocks \(B_a\):
for each \(b\in B\) there is exactly one \(a=x\oplus b\).
For each \(\theta\), the geometric mean over \(a\in X\) of
\[
 Y_a(\theta)=\prod_{x\in B_a} F_x(\theta)^{N/D}
\]
is therefore exactly \(\prod_{x\in X} F_x(\theta)\). Its arithmetic
mean is an upper bound. For each fixed \(a\), summing \(Y_a\) over
nonzero \(\theta\) gives \(C_q(N/D)^D-1\), because evaluation on
\(B_a\) is a bijection and takes zero to zero. Averaging over \(a\)
yields the same bound on the sum over nontrivial characters.
[Lean regular-cover inequality](RegularBasisFourier.lean)

For (2), group residues by distance from zero. For
\(1\le k\le q/2\),
\(1-\cos(\pi k/q)=2\sin^2(\pi k/(2q))\ge2k^2/q^2\).
The sine bound follows from concavity on \([0,\pi/2]\).
Thus the contribution at distance \(k\) is at most
\(e^{-2rk^2/q^2}\le e^{-2rk/q^2}\). Sum at most two residues
per distance and then bound the resulting geometric series.
When \(q=2^{\lfloor cn\rfloor}\), the entropy bound on \(D\)
gives \(r/q^2\ge 2^{(1-h_2(\alpha)-2c)n}\). Consequently
\(D(C_q(r)-1)\to0\), which proves the asymptotic claim.

## Consequence for unrestricted circuits

At every fixed \(\alpha<1/2\), with probability at least
\(1-2^{-\Omega_\alpha(nD)}\) over \(z\), every Boolean representative
of its exact degree-\(\lfloor\alpha n\rfloor\) profile requires
\(\Omega_\alpha(D)\) full-binary gates. Circuits have \(n\) input
bits, two constants, unrestricted fan-out and depth, and may
use every two-input Boolean gate. The lower bound is nonuniform.

A circuit of size at most \(s\) is encoded by a gate count,
a sequence of pairs of earlier wires and four-bit truth tables,
and one output wire. For \(s\le D\le2^n\) the number of descriptions
is at most \(2^{2n+3+(2n+6)s}\). Each circuit contributes at most
one reachable modular profile. By (1), choosing
\(s=\lfloor cD/8\rfloor\) makes the probability of even one such
circuit at most \(2^{-\Omega_\alpha(nD)}\). This also bounds the
probability that an exact profile has a small representative.
For example at \(\alpha=1/3\) one can take \(c=1/32\).
The one-coordinate support proof below gives no uniformity
at this order. It is useful on domains where the translate
cover is unavailable.
[Support-based bound and its hypotheses](FourierMomentProfiles.md)

This provides random hard profiles, with typical complexity
exponential in the address length \(n\). The experiment draws
\(2^n\) bits. The proof leaves open how to name a hard profile
by a polynomial-time rule in an input length suitable for
\(P\) versus \(NP\).

## Generality and verification

For the finite analytic inequality, one only needs a collection
of blocks whose evaluation maps are bijections and which cover
each row of the moment matrix exactly the same number of times.
For a domain obtained by deleting \(u<N/D\) cube points, retain
the translates that do not meet the deletions. Their number
\(L\) is at least \(N-uD\), and each remaining point appears in
at most \(D\) retained blocks. Since \(0\le F_x\le1\),
the geometric mean with power \(L/D\) now bounds the full product
from above. The same proof gives (1) with \(C_q(L/D)\) for that
punctured domain.

The adjacent Lean files check the equal-incidence product
inequality for nonnegative factors, its off-zero specialization
for bijective coordinate systems, and injectivity of modular
evaluation on each Hamming ball. The cardinality step turning
injectivity into a bijection, Fourier inversion, quantitative
bounds and circuit-count consequence are proved in this note. The
support-based proof uses the finite-grid minimum-weight principle
of Bishnoi, Clark, Potukuchi and Schmitt. Kuperberg, Lovett and
Peled likewise analyze characteristic functions of random profile
vectors to prove regular-structure existence. In (1) the upper
bound comes from a regular cover by invertible evaluation blocks
and controls every residue of the profile.
[Finite-grid minimum weight](https://arxiv.org/abs/1508.06020)
· [Local-limit analysis of combinatorial structures](https://arxiv.org/abs/1302.4295)
