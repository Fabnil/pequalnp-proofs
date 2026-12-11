# Deterministic local-maximum rounding for the KT17 ratio

A deterministic polynomial-time bit algorithm can find a proper
\(O(n^{1/6+\varepsilon})\)-coloring of any promised 3-colorable graph,
for each fixed \(\varepsilon>0\), using the ordinary-vector-coloring
cover argument of Deguchi, Kawarabayashi, H. Yoneda and M. Yoneda.
For KT17 it suffices to use their ordinary vector \(k\) result at
\(k=3.01\) and degree cutoff \(n^{0.62}\). This gives the parent’s
ratio bound with room to spare.

The derandomization uses a logarithmic-dimensional vector coloring.
A constant-mesh Gaussian grid has polynomially many points in this
dimension. A one-sided lower bound for vertices of high winning
probability suffices to run the Gaussian cover-lifting argument.

## 1. The exact interface to the cover argument

For a set of vertices \(F\), let \(P_F(x)\) denote the probability
that \(x\) has the largest Gaussian projection among itself and its
neighbors in \(F\), using a fixed ordering on vertices for ties.
Zero padding a smaller embedding to the source's ambient
dimension preserves all of these Gaussian projections.
For an ordinary vector \(k\)-coloring and maximum degree
\(\Delta\le n^\beta\), with \((k-2)/k<\beta\le1\), set
\[
 \ell=\lceil\log_2 n\rceil,\qquad
 a=\frac{(k-2)\beta}{2+k\beta},\qquad
 \delta=n^{-a}\ell^{-C_\ell}.
\]
Here \(C_\ell\) is the fixed constant in Appendix A.3 of the
source. For sufficiently large \(n\), its cover-lifting proof rules
out any nested sequence
\[
 V=F_0\supseteq F_1\supseteq\cdots\supseteq F_\ell\ne\varnothing,
 \qquad P_{F_{j-1}}(x)<\delta\quad(x\in F_j,\ 1\le j\le\ell).
\]
In Lemma 32, sampling and empirical accuracy are used to obtain
exactly these two properties. From the choice of the final root
onward, the proof uses only the nested cores, their true local-max
probabilities, and the vector coloring. Appendix A.3 replaces the
initial-cover and lifting lemmas by Lemmas 51 and 56 for ordinary
vector colorings. The argument evaluates the covers using a fresh
Gaussian, so even cores chosen deterministically from the entire
embedding are fixed for this analysis.
[Deguchi, Kawarabayashi, Yoneda and Yoneda, Lemma 32 and Appendix A.3](https://arxiv.org/pdf/2610.35859v1)

## 2. Deterministic logarithmic-dimensional vector coloring

Choose fixed rationals \(3<k_0<k\). When applying the sparse algorithm
directly to a graph, the diagonal-one SDP for vector \(k_0\)-coloring
has a fixed margin on a 3-colorable input. If \(X_*\)
is the diagonal-one Gram matrix from an actual 3-coloring, then
\((1-\theta)X_*+\theta I\) has smallest eigenvalue at least
\(\theta\) and edge entries \(-1/2+\theta/2\). Choose a constant
positive rational \(\theta\) so that these edge entries are strictly
less than \(-1/(k_0-1)\). Apply weak feasibility in the affine space
of off-diagonal entries, using a smaller positive spectral floor
and edge slack. There is a ball of constant radius in the feasible
set in these coordinates and the set lies in a ball of polynomial
radius. Rational symmetric elimination gives a polynomial-bit
separation oracle for the PSD constraint. The ellipsoid method
runs in polynomial bit time. A rational Gram matrix with positive
spectral floor can be factored to any specified polynomial
precision by rational elimination and square-root approximation.

Apply deterministic Johnson–Lindenstrauss reduction to the
approximate rows and their pairwise differences, with sufficiently
small fixed distortion. Normalize the resulting rows. The
squared-norm and distance guarantees, polarization, and the
strict gap between \(1/(k_0-1)\) and \(1/(k-1)\) give the ordinary
vector \(k\)-coloring guarantee. The directions have the form
\(v_x=z_x/\|z_x\|\) for rational \(z_x\ne0\), in dimension
\(d\le D\ell\) for a constant \(D\ge1\). At rational grid centers
their projections can be compared exactly: first use signs, and
when both signs agree compare the squared rational numerators
over the squared norms, with order reversed in the negative case.
[Engebretsen, Indyk and O’Donnell, deterministic dimensionality reduction](https://www.cs.cmu.edu/~odonnell/papers/eio02.pdf)

### An explicit bit algorithm for the dimension reduction step

The following slower conditional-expectation implementation
suffices if the arithmetic model of the dimension-reduction
routine is left implicit. Fix small rational \(\rho>0\). For
each of the polynomially many nonzero vectors whose length is
to be preserved, approximate its unit direction by a vector
\(u_i\) with common mesh \(1/Q\), \(Q=O(d_0/\rho)\), where \(d_0\)
is the original dimension. The \(\ell_1\) error can be chosen at
most \(\rho/100\). Let \(p_i=\|u_i\|^2\). We choose \(r=O(\log n)\)
independent sign rows by conditional expectations. Write
\(Y_{ji}=\langle \sigma_j,u_i\rangle/\sqrt{p_i}\).

For a random sign row, \(E Y_{ji}^2=1\) and \(E Y_{ji}^4\le3\).
The fourth-moment bound and \(e^{-u}\le1-u+u^2/2\) for \(u\ge0\)
give \(E e^{-\lambda Y_{ji}^2}\le e^{-\lambda+2\lambda^2}\).
For the upper tail, the standard Gaussian identity for
\(e^{\lambda y^2}\) and \(\cosh u\le e^{u^2/2}\) give
\(E e^{\lambda Y_{ji}^2}\le(1-2\lambda)^{-1/2}
 \le e^{\lambda+2\lambda^2}\) for \(0<\lambda\le1/4\).
Thus at \(\lambda=\rho/4\) the two exponential violation
potentials per vector have total expectation at most
\(2 e^{-\rho^2 r/8}\). Choose \(r\) large enough that the sum
over vectors is at most \(1/4\).

Given any prefix of fixed signs, the conditional potential is a
sum of products of independent row contributions. In a row,
the unfixed summands of \(\langle\sigma_j,u_i\rangle\) have common
grid denominator \(Q\); their signed integer sum distribution
is an elementary counting DP with \(O(Qd_0)\) positions.
The exponential arguments are rational, of magnitude
\(O(rd_0)\), since \(Y_{ji}^2\le d_0\). Taylor approximation
with polynomially many bits computes each of the two candidate
conditional potentials to absolute error \(1/(16rd_0)\).
Choosing the smaller approximate value raises the exact
conditional potential by at most \(1/(8rd_0)\) each time.
The final potential is at most \(3/8<1\), so no length
constraint is violated. Translating back from the rounded unit
directions costs \(O(\rho)\) in the relative norm estimate:
\(\|A(u_i-w_i/\|w_i\|)\|_2\le
 \|u_i-w_i/\|w_i\|\|_1\) for the normalized sign matrix \(A\).
This is a polynomial bit-time construction with output dimension
\(O(\log n)\) for fixed distortion. For the final normalized
rows the common factor \(1/\sqrt r\) cancels.

## 3. A polynomial grid with exact rational weights

Let \(h=1/J>0\) be a sufficiently small **fixed** rational mesh
with integer \(J\). For a fixed \(R\) enumerate
\[
 Z=\{z=hm:m\in\mathbb Z^d,\ \|z\|^2\le R^2\ell\}.
\]
There are \(n^{O(1)}\) points. Indeed
\(\sum_i |m_i|\le \sqrt d\,\|m\|\le
 JR\sqrt D\,\ell\). The signs and unary encodings of the
absolute values, with one delimiter per coordinate and padding
to fixed length, inject this set into binary strings of length
\(O(\ell)\). A depth-first enumeration prunes a partial
integer vector once its squared norm exceeds the budget.
At any one depth, zero padding injects its reachable prefixes
into \(Z\); testing the range of a new coordinate needs only
\(O(\sqrt\ell)\) integer tests per prefix.

Write \(s_z=\|z\|^2/2\) and choose one integer
\(M=O(\ell^2)\) so that \(2s_z\le M\) and \(2s_z^2\le M\)
for all centers. Use exact rational weight
\[
 a_z=(1-s_z/M)^M.
\]
The inequalities for \(\log(1-s/M)\), or
\(\log x\le x-1\) applied to \(x=1-s/M\) and to \(1/x\),
give
\[
 e^{-1-s_z}\le a_z\le e^{-s_z}.
\]
All weights share a denominator \((2J^2M)^M\), so the
algorithm uses the positive integers
\((2J^2M-\sum_i m_i^2)^M\). Their bit lengths are polynomial
in \(\ell\).

Use \(C_z=z+[-h/2,h/2)^d\) for the grid cells, and let \(\gamma\)
be standard Gaussian measure in dimension \(d\).
On \(C_z\) the change in squared norm divided by two is at
most \(b\ell\), where
\(b=Rh\sqrt D/2+h^2D/8\). Therefore for any set \(H\subseteq Z\),
\[
 \frac{\sum_{z\in H}a_z}{\sum_{z\in Z}a_z}
 \ge e^{-1-2b\ell}\,\gamma\left(\bigcup_{z\in H}C_z\right).
\]
This follows by using the lower weight bound in the numerator,
the upper weight bound in the denominator, and Gaussian mass
at most one for the disjoint cells.

## 4. A one-sided local-maximum probability bound

Choose fixed \(R\) large enough that
\(\gamma(\|g\|>R\sqrt{\ell}/2)\le n^{-4}\);
the exponential moment \(E e^{\|g\|^2/4}=2^{d/2}\)
suffices. Put \(\tau=3h\sqrt D/2\).
If \(x\) wins at \(g\) in core \(F\), translate \(g\)
by \(\tau\sqrt{\ell}\,v_x\). For every neighbor \(y\)
of \(x\), the score difference increases by at least
\(\tau\sqrt{\ell}\), because
\(\langle v_x,v_y\rangle\le0\).
Rounding the translated point to its cell center alters the
difference by at most \(h\sqrt{D\ell}\), so \(x\) strictly
wins at this center. When \(\|g\|\le R\sqrt{\ell}/2\),
the center belongs to \(Z\) for sufficiently small fixed \(h\).
The translated Gaussian mass is at least
\(\exp(-(\tau R/2+\tau^2/2)\ell)\) times its original mass,
by comparing the Gaussian densities pointwise.

Let \(q_F(x)\) be the normalized exact grid weight of the
centers at which \(x\) wins. Combining these claims gives
\[
 q_F(x)\ \ge\
 e^{-1-(2b+\tau R/2+\tau^2/2)\ell}
 \left(P_F(x)-n^{-4}\right).
\]
The exponent loss in \(n\) is arbitrarily small by decreasing
the fixed mesh \(h\). The proof holds simultaneously for every
core and vertex. It assumes no relation between the input
and the grid beyond \(d\le D\ell\) and the nonpositive edge
inner products.

## 5. Deterministic core pruning and the KT17 guarantee

Fix any rational \(t\) strictly between \(a\) and the desired
coloring exponent \(\alpha\), and choose the grid loss smaller
than \(t-a\). Use \(B=\lceil n^t\rceil\) and
\(K=\lfloor n/(2\ell B)\rfloor\). Integer arithmetic computes
\(B\) by comparing fixed powers. At each round enumerate all
grid winners inside the core. They are independent sets.
Return any of size greater than \(K\). If there is none, discard
vertices with \(q_F(x)\ge1/B\). Since the weighted average
sample size is at most \(K\), each round discards at most
\(BK\) vertices. The final core remains of size at least \(n/2\).
For sufficiently large \(n\), \(P_F(x)\ge\delta\) implies
\(q_F(x)\ge1/B\), so every survivor has \(P_F(x)<\delta\).
The resulting sequence of cores is ruled out by the cover
argument in section 1. All loops are polynomial in the
input length, and their running time can be bounded even on
inputs outside the promise. The finitely many small sizes can
be handled by a fixed finite cutoff and exhaustive search.

To use the dense wrapper take \(\beta=1-2\alpha\).
At \(k=3\), \(a=\beta/(2+3\beta)<\alpha\) whenever
\(\alpha>1/6\). This strict inequality persists for \(k>3\)
sufficiently close to 3. Therefore the deterministic sparse
algorithm supplies the independent sets used by Theorem 1
of Deguchi et al., which restates the KTY degree split and
deterministic combinatorial dense-progress composition.
It yields \(n^{\alpha+o(1)}\) colors. For a fixed target
\(\varepsilon>0\) choose \(\alpha\) strictly between \(1/6\)
and \(1/6+\varepsilon\) as well as \(\alpha\le1/4\).
[Degree split and dense progress](https://arxiv.org/pdf/2406.00357#page=5)
[Oracle formulation of the wrapper](https://arxiv.org/pdf/2610.35859v1#page=5)

For the live KT17 ratio card, the specific values
\(\alpha=19/100,\ \beta=31/50,\ k=301/100,\ t=9/50\)
give \(a=3131/19331\). A loss \(1/200\) suffices since
\(a+1/200<t<\alpha<198/1000\). Thus there is a deterministic
polynomial bit algorithm for an \(O(n^{0.194})\)-coloring,
after absorbing the smaller-order term in the exponent.
The largest color class in the selected subset \(u\) gives the
parent's \(\lfloor |u|/|I|\rfloor^{1000}\le Dn^{198}\)
guarantee for a single global constant \(D\). The compiler may
return the complete list of the coloring's class masks. This
works for every \(u\) with one graph-dependent output, and the
compiler can ignore the selector suffix. On arbitrary input strings,
decode the binary header and check that \(n^2\) adjacency bits
are present before processing a graph, so a large header with
a short body cannot make the function take superpolynomial time.

[Exact Desk parent](https://opengoat.com/c/pnp/t/6d1b504f930f8aca739b06bfa16efc8650e934042e3851a8c510629ebf9c1245.json)

[Largest color class in Lean](KT17ColorFiber.lean) ·
[Weighted core in Lean](KT17WeightedCore.lean) ·
[Rational weights and exponents in Lean](KT17RationalWeights.lean) ·
[Gaussian density and rounding in Lean](GaussianGridGeometry.lean) ·
[Polynomial grid cardinality in Lean](LatticeBall.lean) ·
[Exact Desk output adapter in Lean](KT17MaskList.lean)

The proof above is in the uniform deterministic bit model. The
Lean files check finite and analytic interfaces. A formalization of
the cited cover and dense-progress theorems, and a complete TM2
realization linked to the exact Desk bit-string type, are separate
certificate obligations.
