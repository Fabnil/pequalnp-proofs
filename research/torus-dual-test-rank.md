# How many dual directions can rule out torus approximation?

Let \(Q=\{0,1\}^n\), and let \(L_d\subseteq\mathbb R^Q\) be the evaluation space of real multilinear polynomials of degree at most \(d\). For a Boolean target \(f\), write \(y=f/2\). Its degree-\(d\) torus approximation error is
\[
 \inf_{z\in\mathbb Z^Q,\ p\in L_d}\|y+z-p\|_\infty.
\]
For a fixed integer lift \(z\), linear programming duality says that error greater than \(\epsilon\) is equivalent to some \(w\in L_d^\perp\) satisfying
\[
 |\langle w,y+z\rangle|>\epsilon\|w\|_1 .
 \tag{1}
\]
A torus lower bound needs this for every lift. Krishan and Vishwanathan give this dual formulation, apply a single integer test to AND for logarithmic degree bounds, and propose using several dual vectors for stronger bounds. The following estimate concerns any prescribed span of tests, including real tests with irrational coefficients. [Dual formulation and multi-vector proposal](https://arxiv.org/html/2607.12346v1)

## Simultaneous compatibility even with inspected entries

Fix \(W\le L_d^\perp\), a set of points \(T\subset Q\) with \(|T|<2^{d+1}\), and arbitrary integer values for \(z\) on \(T\). Define
\[
 r=\dim_{\mathbb R}\operatorname{span}_{\mathbb R}
       \{w\in W:w(x)\in\mathbb Z\ \text{for all }x\notin T\}.
\]
There is an absolute \(C\) such that if
\[
 \epsilon>\frac{C r\sqrt{\log(2+r)}}{\,2^{d+1}-|T|\,},
 \tag{2}
\]
then, for every real target table \(y\), there exist a single integer lift \(z\) extending the prescription and a single error table \(e\) with \(e|_T=0\) and \(\|e\|_\infty\le\epsilon\) such that
\[
 y+z-e\in W^\perp.
 \tag{3}
\]
The formula includes \(r=0\), in which case every positive tolerance works. In particular every test in \(W\) fails (1) simultaneously for this same lift. The test subspace may depend on the target.

For \(T=\varnothing\), \(r\) is the rank of the integer annihilators in \(W\), at most the real dimension of \(W\). At error \(n^{-A}\) for fixed \(A>0\), a fixed span that certifies a superlogarithmic degree bound must have dimension at least \(2^{d-O(\log n+\log(d+2))}\). The same obstruction holds for a deterministic selection of tests based on inspecting polynomially many coordinates of the lift. Follow an arbitrary consistent inspection transcript, fix the values read and the span of all tests selected on that transcript, then apply (2). The extension produces exactly that transcript. This statement covers inspection of individual lift entries. It gives no bound for choices based on arbitrary global measurements of the lift.

For a fixed family of tests, one can also put the lift in the usual form \(z(1_S)=0\) for \(|S|\le d\). Subtract the degree-\(d\) integer polynomial interpolating its lift values at these points by Boolean Möbius inversion. This preserves (3) because every test annihilates \(L_d\). The normalization claim applies to the fixed-family case. The separate inspected-entry claim allows any prescribed set of fewer than \(2^{d+1}\) points.

## The support and lattice arguments

**Finite support.** A nonzero table \(w\) with values in an additive abelian group whose moments against all coordinate monomials of degree at most \(d\) vanish has at least \(2^{d+1}\) nonzero entries. To see this, split on one coordinate and induct on the number of coordinates. If one slice is zero, the other has the original vanishing moments. If both are nonzero, the monomials \(x_i m\) identify the 1-slice moments up to degree \(d-1\). Subtracting those from the \(m\)-moments gives the corresponding 0-slice moments. The induction counts at least \(2^d\) nonzero entries in each slice. The base case of no required moments needs one nonzero entry. In dimension zero, the constant moment already excludes a nonzero annihilator. This works over the reals and over the integers, and in the latter case gives an \(\ell_1\) lower bound. [Finite Lean proof](TorusMomentRank.lean)

**Projection.** Put \(Q'=Q\setminus T\) and extend the prescribed part of \(z\) by zero on \(Q'\); add this fixed table to \(y\) to obtain \(y'\). View \(\mathbb R^{Q'}\) as a coordinate subspace. The orthogonal projection \(A=P_W|_{\mathbb R^{Q'}}\) is surjective. Otherwise a nonzero \(w\in W\) perpendicular to its image would be supported on \(T\), violating the support bound. Let \(G=\overline{A\mathbb Z^{Q'}}\). Write it as \(U\oplus\Lambda\), where \(U\) is the maximal vector subspace contained in \(G\) and \(\Lambda\) is a full lattice in \(E=W\cap U^\perp\). For completeness, \(G\cap E\) is discrete: a sequence of nonzero members tending to zero would, by taking a convergent subsequence of normalized directions and then integer multiples, force another line into \(G\). Its span is all of \(E\) because the images of the coordinate vectors span \(W\). This proves the claimed splitting.

**Dual width.** The dual lattice \(\Lambda^*\), as a set of vectors in \(W\), is exactly the set defining \(r\). Being integral on every projected unit vector \(A e_x\), \(x\in Q'\), is the same as having integer coordinates on \(Q'\). By continuity it is the same as being integral on all of \(G\), which forces orthogonality to \(U\) and integrality on \(\Lambda\). Each nonzero \(w\in\Lambda^*\) has at least \(2^{d+1}-|T|\) nonzero integer coordinates on \(Q'\). Consequently the zonotope \(K=P_E[-1,1]^{Q'}\) has lattice width
\[
 \min_{0\ne w\in\Lambda^*} 2\sum_{x\in Q'}|w(x)|
 \ \ge\ 2(2^{d+1}-|T|).
\]

**Rounding.** For \(r>0\), the flatness theorem bounds the width of a lattice-free convex body in dimension \(r\) by \(O(r\sqrt{\log(2+r)})\). Choose \(\rho<\epsilon\) so that the width of \(\rho K\) exceeds this bound, using (2). Thus the translate \(-P_E y'+\rho K\) contains a lattice point. Equivalently, there is \(e_0\in\mathbb R^{Q'}\) with \(\|e_0\|_\infty\le\rho\) such that \(P_E(e_0-y')\in\Lambda\). Hence \(P_W(e_0-y')\in G\). Pick a free integer lift \(z'\in\mathbb Z^{Q'}\) with \(A z'\) arbitrarily close to this last vector. Correct the difference using any fixed linear right inverse for \(A\). The correction can have supremum norm less than \(\epsilon-\rho\), giving \(A e=P_W(y'+z')\) exactly. If \(r=0\), take \(e_0=0\) and use density directly. This proves (3). The argument is an existence statement. [Letwin, Reis and Rothvoss, Corollary 1.4](https://arxiv.org/html/2610.29238v2)

Another consequence of the same finite support bound is exact **integer interpolation** on any \(T\) with \(|T|<2^{d+1}\): every prescribed integer table on \(T\) extends to an integer-coefficient polynomial of degree at most \(d\). The evaluation matrix with rows indexed by \(T\) and columns by the allowed monomials has full row rank over every prime field, since a row dependence would extend by zero to a forbidden table of small support. Its Smith normal form therefore has every row invariant factor one. In particular, if the only extra requirement is prescribing lift entries and error there is allowed, first apply (2) with \(T=\varnothing\) and then add this integer polynomial to the lift. This keeps the original error threshold.

## Checks on the scope of the barrier

A single signed \((d+1)\)-dimensional face derivative has \(\ell_1\)-norm \(2^{d+1}\). For a Boolean target that is one at exactly one vertex of that face, its test value on \(f/2+z\) is a half-integer. On the span of this test the necessary tolerance is exactly \(2^{-d-2}\), attained by a constant-magnitude signed correction on the face. Thus the factor \(2^{-d}\) in the one-test case is sharp. The theorem permits high-dimensional, implicitly specified proofs that use different witnesses for lifts that share a given limited transcript. It does not bound the circuit size of the target.

For symmetric targets there is an explicit version for the entire space of symmetric tests. Choose a univariate polynomial of degree \(2s-1\) in the Hamming weight whose values agree with \(y\) on the first \(s\) and last \(s\) layers, for \(1\le s\le n/2\). On every other layer, choose the **sum** of the integer lift entries so that the layer average of \(y+z\) is nearest to the polynomial. The spacing for these layer averages is \(1/\binom{n}{j}\) at weight \(j\), so the error is at most \(1/(2\binom{n}{s})\). A constant correction on each layer makes the layer averages exact. Every symmetric annihilator of degree \(d\ge2s-1\) then gives zero on the corrected lift. At any fixed inverse-polynomial tolerance this construction uses constant \(s\) for large \(n\). The result concerns symmetric **tests** applied to asymmetric lifts. The known lower bounds for symmetric torus polynomials restrict the polynomials themselves. [Krishan and Vishwanathan, symmetric case](https://arxiv.org/html/2607.12346v1)

## A sharp logarithmic example for a coherent cut

Here is an explicit family where torus approximation of the cut has an exact order of growth. Let \(L=2^h\) and use \(L+h\) pins, consisting of an \(L\)-bit table \(X\) and an \(h\)-bit address \(A\). Build the binary selector tree for \(X_{\operatorname{value}(A)}\) with \(p=L-1\) binary multiplexer gates. Each gate output \(v\) is constrained by four ternary clauses. At its address bit \(a=0\), two clauses impose equality to its left input, and at \(a=1\), two impose equality to its right input. The formula has \(4p\) clauses and \(12p\) occurrences. Every pin input has one satisfying extension, obtained by evaluating the tree.

Put the root gate first, as the most significant witness bit. Order the \(p\)-bit addresses in the second pass of [OrderedWitnessCut](OrderedWitnessCut.lean) using this witness order. Every coherent cut at the clear state-1 clock \(2^{p-1}\) gives \(X_{\operatorname{value}(A)}\), with the other clock and state bits fixed. The cut uses \(L+h\) pin bits, \(p+O(1)\) local layer bits and two state bits in padded binary blocks. The verifier and the succinct phase description are linear in \(L\), while the expanded graph is exponential.

For fixed \(\epsilon\le1/8\), the torus degree of the index bit on these pins is \(\Omega(h)\). If a degree-\(d\) torus approximant existed for it, every Boolean function on \(h\) bits would have a degree-\(d\) approximant, by fixing the table to its truth table. But there are \(D=\sum_{j\le d}\binom{h}{j}\) polynomial coefficients. Reduce them modulo one and round them on a grid of mesh \(1/(32D)\). The resulting approximant moves by at most \(1/32\) on every input. Each rounded table represents at most one Boolean target with error at most \(1/8+1/32<1/4\). For \(d\le h/4\), there are at most \((32D+1)^D=2^{o(2^h)}\) grid choices by the entropy bound. There are \(2^{2^h}\) Boolean targets. This proves the lower bound and transfers it to the cut by the fixed restriction.

For the matching upper bound, use the standard cut constructed from this total selector. On each address word \(A\), every witness bit is a selected raw table tap. Its clear-state comparison \(J\le u(X,A)\), where \(u\) is the witness, is a disjoint union of at most \(p+1\) affine cells in \((X,J)\), by partitioning by the first differing bit or equality. Including the fixed word \(A\) leaves each cell affine. The ordinary Walsh \(\ell_1\)-norm of any affine-cell indicator is one, so the comparison has Walsh \(\ell_1\)-norm at most \(L(p+1)\). The other labels of the selector-guided cut have fixed phase and state masks. Each binary-aligned phase or boundary range has a polynomial-size disjoint expansion by fixed bits and prefix tests, so the whole cut has polynomial Walsh \(\ell_1\)-norm. Osaki and Mori's Torus Fourier theorem gives degree \(O(\log(L/\epsilon))\) for its half-valued label. Consequently the minimum torus degree of a coherent cut for this family is \(\Theta(\log L)\) at any fixed \(0<\epsilon\le1/8\). [Selector-guided cut](ordered-cut-witness-search.md) · [Osaki and Mori, Theorem 1](https://arxiv.org/html/2611.32163v1)

The previously used inner-product witness bit is exactly a degree-two torus polynomial, since \(\tfrac12\sum_i x_i y_i\) modulo one is the half-valued bit. The lower bound above instead uses the range of functions obtained by specializing the table pins of one explicit verifier. It does not imply a circuit lower bound from the general ACC torus degree upper bound, which is already polylogarithmic. Our obstruction explains the additional requirement on a proof by fixed moment tests in that regime. [Osaki and Mori, Theorem 2](https://arxiv.org/html/2611.32163v1)

Lean checks the finite support bound for arbitrary additive groups and the integer mass corollary. The flatness application, integer interpolation, symmetric-test example and indexed cut estimates are proved in the text.
