# Proof certificates for binary matrix rigidity

Let \(A\in\mathbb F_2^{n\times n}\), \(1\le r<n\), and \(D\ge0\).
A certificate of rigidity can refute the existence of binary
factors \(X,Y\) of inner dimension \(r\) and correction bits
\(e_{ij}\) satisfying \(XY=A+E\) over \(\mathbb F_2\) and
\(\sum_{ij}e_{ij}\le D\) over \(\mathbb Z\). This section concerns
proofs of this fixed kind, on an explicit input of \(n^2\) bits.

## Exponential proof size for particular encodings

Start with the **simple bamboo-tree CNF** of the weak rank principle
in [Garlík, Gryaznov, Ren and Tzameret, Definition 6.1](https://arxiv.org/pdf/2608.08760).
For each cell use prefix bits \(u_{ij,k}\). The base constraint is
\(u_{ij,1}=x_{i1}y_{1j}\) and successive gates use
\(u_{ij,k}=u_{ij,k-1}\mathbin{\oplus}(x_{ik}y_{kj})\), with the
clauses of that definition. Change the terminal unit clause to the
two-clause Boolean equality \(u_{ij,r}=A_{ij}\mathbin{\oplus}e_{ij}\).
Conjoin a polynomial-size CNF encoding of \(\sum e_{ij}\le D\),
such as a binary adder circuit with a comparison to \(D\). Its
auxiliaries depend only on the errors and the integer threshold.

Set every error variable to zero and the adder and comparison
auxiliaries to their values at zero. The correction clauses become
exactly the terminal clauses of the original weak-rank CNF. Every
Sherali–Adams (SA) refutation restricts under a Boolean substitution
to an SA refutation of the remaining constraint system, with no
increase in size. The multipliers and nonnegative combinations of
products of literals restrict to the same types of expressions.
Consequently their Theorem 6.11 gives the lower bound
\[
     (\sqrt{8/7})^{(r-4)/8-1}
\]
for \(r\ge20\) and \(r\equiv4\pmod{16}\). For other \(r\ge20\),
first restrict to the nearest smaller such \(r'\) by fixing the last
\(r-r'\le15\) inner factor coordinates to zero and the trailing prefix
bits to \(A_{ij}\). The first trailing gate now makes \(u_{ij,r'}\)
equal to \(A_{ij}\), and the rest are satisfied. Thus the asymptotic
bound \(2^{\Omega(r)}\) holds uniformly for all sufficiently large \(r\).

The same transfer applied to the separately encoded product bits of
their Definition 5.19 gives a \(2^{\Omega(r)}\) size lower bound
for polynomial calculus with resolution over \(\mathbb F_2\), by
Theorem 5.20. The theorem applies when \(r\ge16\) is divisible
by 8 and the same trailing restriction covers other large \(r\).
Their Theorem 5.18 gives \(2^{\Omega(r)}\) size lower bounds for
sum-of-squares or polynomial calculus with resolution in
characteristic different from 2 for their perfect-matching CNF,
as well as \(2^{r^{\Omega(1)}}\) for \(\mathrm{AC}^0\)-Frege at
fixed depth. For the latter transfer, put both parity versions of
each cell's matching gadget in the near-rank encoding, gated by its
error bit. Zero errors leave exactly the fixed-\(A\) gadget and
remove the other guarded clauses. These claims use the indicated
encodings. The literature's sum-of-squares bound for the matching
encoding does not give a lower bound for the simple parity chain.

These size bounds apply to every \(A\) with \(R_r(A)>D\), including
uniformly sampled far inputs at both Desk thresholds. In the regime
\(r/\log n\to\infty\), such refutations cannot serve as certificates
of length polynomial in the explicit input size. A sound algorithm
can certify in other ways. In particular, when \(D=0\), a rank
test by Gaussian elimination is efficient despite these size bounds.
[Rank principle and proof systems, Theorems 5.18, 5.20 and 6.11](https://arxiv.org/abs/2608.08760)

## Local moments and the row-degree cutoff

For selected row and column sets \(I,J\) with \(|I|+|J|\le r\),
take the uniform law of independent row factors
\((x_i)_{i\in I}\subseteq\mathbb F_2^r\) and independent column
factors \((y_j)_{j\in J}\subseteq\mathbb F_2^r\) with fixed
pairings \(x_i\cdot y_j=A_{ij}\). Nonemptiness follows by taking
the \(x_i\) to be distinct coordinate vectors and using disjoint
unused coordinates to make the \(y_j\) independent.

These laws are consistent under removing rows and columns. For one
additional row, the map pairing a candidate row with the existing
column factors has rank \(|J|\), and the specified affine fiber has
\(2^{r-|J|}\) elements. Its intersection with the existing row
span is empty if the specified pairing vector is outside the image
of \(A[I,J]\) on row coefficients. Otherwise that intersection has
\(2^{|I|-\operatorname{rank} A[I,J]}\) elements. This number depends
only on the index sets and \(A\). Thus excluding the row span
leaves the same strictly positive number of extensions at each
smaller assignment, and restriction pushes the uniform distribution
to uniform. By symmetry the same holds on adjoining a column.
The field-size powers in the argument extend to any finite field
with the corresponding full-rank convention. Lean checks the
fiber-cardinality and subtraction lemmas in
[LocalFactorFibers.lean](LocalFactorFibers.lean).

Each individual factor bit mentions one row or column block.
Each prefix or product auxiliary mentions the two factors of its
cell. Define their values by the same gates on the local assignment.
Assign corrections and budget wires the zero-error evaluation.
For a set of variables whose combined support mentions at most
\(r\) factor blocks, these assignments give consistent marginals
that satisfy every constraint drawn from the set. A wider
local predicate on a fixed rectangle is also valid if it is a
consequence of the fixed pairings and its full block support is
included in this budget.

For the ordinary CNF Sherali–Adams convention, encode a clause
by the equation that its product of falsifying literals is zero,
and include Boolean axioms. Use total degree before cancellation
in a certificate \(-1=\sum_i h_i f_i+J\), with \(J\) a nonnegative
linear combination of products of literals. Every product of a
monomial multiplier and its clause of degree at most
\(\lfloor r/2\rfloor\) mentions at most \(r\) factor blocks.
Take expectations of these products under the local marginals.
All axiom multiples vanish, the conical junta stays nonnegative,
and the constant \(-1\) remains negative. This proves the degree
lower bound directly for the two prefix encodings, independently
of the imported size theorem. Equivalently, at block level one
can use the consistent local distributions on every set of at
most \(r\) whole factors. The independent-frame construction is
closely related to the paired-frame distributions used with
odd-weight anchors in Section 6.1 of the weak rank principle
paper. The fiber-count argument here uses the unanchored system.
[Lemma 6.4 of the weak rank principle paper](https://arxiv.org/pdf/2608.08760)

## Why these local moments fail sum-of-squares positivity

Choose \(t\) with \(2t\le r\), and use the factor-bit polynomials
\(\chi_S=\prod_{i\in S}(1-2x_{i,1})\) for every \(|S|\le t\).
For distinct \(S,T\), their product reads the sign of the first
coordinate of the sum of the independent rows from
\(S\mathbin{\triangle}T\). This sum is uniform among nonzero
vectors by invariance of the row-only local distribution under
invertible linear maps. Thus its sign expectation is
\(-1/(2^r-1)\). The diagonal expectations are one. If
\(M=\sum_{j=0}^t\binom n j\) and \(g=\sum_{|S|\le t}\chi_S\),
\[
       \widetilde{\mathbb E}[g^2]=\frac{M(2^r-M)}{2^r-1}.
\]
This is negative whenever \(M>2^r\). Already \(t=1\) works for
\(n\ge 2^r\). For \(6\le r\le n/8\), taking
\(t=\lceil r/\log_2(n/r)\rceil\) gives \(2t\le r\) and
\(\binom n t\ge(n/t)^t>2^r\). The obstruction concerns these
particular local laws. A different positive pseudoexpectation
could still work for the simple prefix encoding.

At zero errors, an upper bound in the exponentially large
one-hot encoding of whole factor variables shows where
positivity can help. Choose \(m\) independent rows of \(A\),
and take \(t\) with \(M=\sum_{j=0}^t\binom m j>2^r\).
Introduce a Boolean indicator for each label in \(\mathbb F_2^r\)
at every factor, including the sum-to-one equation and pairwise
exclusions of two labels for that factor. Include the exclusions
for the incorrect dot product at each cell. For each \(a\in\mathbb F_2^r\)
let \(Z_a\) count the subsets of at most \(t\) of the chosen row
factors that sum to \(a\). Each indicator in \(Z_a\) is a degree-at-most-\(t\)
polynomial in the one-hot variables. Distinct subsets \(S,T\)
have different sums of observed rows, witnessed by some column
\(j\). They cannot both sum to \(a\) in the factors, as can be
proved using the product constraints on their union and this
one column. Formally, multiply the paired indicator by the
sum of the column's one-hot labels. Each assignment in this
expansion either violates a row one-hot constraint or includes
a forbidden row-column pair. Therefore these pairs contribute
zero to degree-\((2t+1)\) moments, and
\(\widetilde{\mathbb E}[Z_a^2]=\widetilde{\mathbb E}[Z_a]\).
Positivity of \((Z_a-1)^2\) gives
\(\widetilde{\mathbb E}[Z_a]\le1\), whereas summing over \(a\)
gives \(M>2^r\). This is a degree upper bound for the
zero-error one-hot encoding, which has exponentially many label
variables. It does not extend at the stated degree to the
polynomial-size prefix encoding or to an unfixed positive error
budget.

A distinct real rank-factorization result of Kunisky and Yu
deduces rigidity lower bounds for algebraic sum-of-squares
refutations by setting a real error matrix to zero. It concerns
real matrix multiplication, while the proof here uses binary
dot products and their Boolean encodings.
[Kunisky and Yu, Corollary 2.15](https://arxiv.org/abs/2611.05250)
