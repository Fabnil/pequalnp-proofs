# The exact number of polynomial support tests for bipartite matching

Fix a nonempty bipartite graph \(G\) with a perfect matching. Discard the edges in no perfect matching, and write \(e,v,c\) for the number of remaining edges, vertices and connected components. With one variable per edge, consider a fixed list of polynomials over a coefficient field \(K\). The list detects a perfect matching in the nonzero support if it has a nonzero value precisely on the positive supports, over every extension field of \(K\).

The **minimum number of outputs is \(e-v+c+1\)**, in every characteristic. For \(K_{n,n}\) this is \((n-1)^2+1\). Over an infinite coefficient field it is attainable by generic entrywise rescalings of the determinant. Over every finite coefficient field it is attainable with a polynomial-size division-free circuit, with degree \(O(n^3\log(n+2))\) for \(K_{n,n}\). The finite-field circuit uses products of conjugate determinants and can be chosen to restrict on every perfect-matching face to the same pure power of the matching monomial, with coefficient one. Even a deterministic algebraic decision tree choosing its zero tests adaptively needs \(e-v+c+1\) tests in the worst case over an algebraically closed field.

The polynomial list is fixed before the input is given. Working over an algebraic closure is equivalent to working over every extension. A counterexample in any extension gives a solution to finitely many polynomial equalities and nonvanishing requirements over \(K\). Introducing inverses for the nonzero values and applying the Nullstellensatz gives a counterexample in an algebraic closure.

## A detector upper bound from the dimension of a witness polytope

Let \(\mathcal W\) be a nonempty antichain of supports in \([N]\), and let
\[
F(X)=\sum_{W\in\mathcal W} c_W X_W,\qquad
X_W=\prod_{i\in W}X_i,\qquad c_W\ne0 .
\]
Let \(D\) be the dimension of the convex hull of the incidence vectors of \(\mathcal W\), and \(d=\max(1,\max_W|W|)\). A positive support \(U\) contains some \(W\). Fix \(W_0\subset U\) in the family. The lattice \(L\) spanned over \(\mathbb Z\) by the differences \(1_W-1_{W_0}\) for \(W\subseteq U\) has rank \(a\le D\). Choose \(a\) coordinates \(J\subseteq U\) whose projection is injective on that lattice. This is possible by choosing a nonsingular minor of a basis matrix over \(\mathbb Q\).

For any \(x\) of support \(U\), the map \(u\mapsto x^u\) is a character of \(L\) into the multiplicative group of the algebraic closure. Via the coordinate injection it extends to a character of \(\mathbb Z^J\). Indeed the projected lattice has finite index, and in Smith normal form each required power has a nonzero root. The extended character gives coordinates \(z\) on \(J\). Form \(y(z)\) with these coordinates, ones on \(U\setminus J\) and zeros off \(U\). For every \(W\subseteq U\), \(y(z)_W/y(z)_{W_0}=x_W/x_{W_0}\). Thus for **every** choice of weights \(A\), the evaluations \(F(A\odot x)\) and \(F(A\odot y(z))\) differ by the same nonzero multiplier \(x_{W_0}/y(z)_{W_0}\).

Put \(r=D+1\). For fixed \(z\in(K^{\rm alg\,*})^a\), each equation \(F(A_j\odot y(z))=0\) cuts a hypersurface or the empty set in the \(N\) independent weight coordinates of \(A_j\). The polynomial is nonzero since the witness monomials in those coordinates are distinct and at least \(W_0\) contributes. The incidence set of common zeros therefore has dimension at most \(a+rN-r<rN\). Projecting to the weights gives a proper closed set after taking its closure. A finite union over positive \(U\) remains proper. This proves that a generic tuple of \(r\) rescaled copies of \(F\) is a valid list. Over an infinite \(K\) one can choose the tuple in \(K\) because a nonzero polynomial cannot vanish on an infinite product grid.

For perfect matching there is also a direct normalization. Prune the edges of \(U\) in no matching of \(U\), which occur in no determinant monomial. Scale the rows and columns to put ones on a spanning forest of the remaining graph, choosing each new vertex's scalar along its forest edge. The \(a\) nonforest edges are the free coordinates. The determinant is multiplied by the product of the row and column scalars, independently of the prescribed weights. Here \(a\) is the dimension of the corresponding face of the matching polytope.

## Descent to the base field by norms

There is a nonzero polynomial \(B\) in the \(rN\) weight coordinates over the algebraic closure that vanishes on every bad tuple, of degree at most
\[
\Delta=2^N(2d)^r .
\]
For each fixed \(U\), regard the incidence equations above as \(r\) equations in the affine coordinates \(z,A_1,\ldots,A_r\). They have degree at most \(2d\) because the normalized \(y_i\) are zero, one or a single coordinate. The closure of the part with all \(z_i\ne0\) is a union of components, of total geometric degree at most \((2d)^r\) by affine Bézout. Linear projection followed by closure does not increase degree. A proper affine variety is contained in a nonzero hypersurface of degree at most its total geometric degree. For an irreducible component project generally to its dimension plus one and pull back a hypersurface equation. Multiply over components and over the at most \(2^N\) supports. [Geometric degree and projection](https://mate.dm.uba.ar/~krick/KrPaSo01.pdf#page=13)

Write \(K=\mathbb F_Q\) and \(E=\mathbb F_{Q^t}\). Let \(t\) be even and large enough that
\[
 t^r\Delta < Q^{t-1}.
\]
One can take \(t=O(N+r\log(N+d+2)+1)\) uniformly for \(Q\ge2\), by taking a sufficiently large constant in this bound. Draw all weights independently and uniformly from the norm-one subgroup of \(E^\times\), which has size \((Q^t-1)/(Q-1)\ge Q^{t-1}\). For each choice of one Frobenius conjugate for every \(A_j\), the resulting tuple has this same product distribution. By the grid zero bound its failure probability is at most \(\Delta/Q^{t-1}\). A union bound over the \(t^r\) possible choices gives a tuple for which **all** such choices are valid. Increasing \(t\) within the displayed order makes the failure probability at most \(1/2\). This is randomized sampling of the constants and unconditional existence of a good fixed list.

Let \(\sigma\) be the \(Q\)-power Frobenius of \(E/K\), and define
\[
P_j(X)=\prod_{a=0}^{t-1}F\bigl(\sigma^a(A_j)\odot X\bigr).
\]
The product is fixed by Frobenius acting on the coefficients, so belongs to \(K[X]\). If all \(P_j(x)\) vanish on a positive support, choose a zero factor from each product. This contradicts the guarantee for that transversal of conjugates. On a negative support every factor vanishes. Moreover, on a minimum witness face \(W\), the restriction is \(c_W^t X_W^t\) because every edge multiplier has norm one. In particular, for a signed witness polynomial \(c_W=\pm1\) the coefficient is exactly one.

If \(F\) has a size-\(s\) division-free circuit, compute \(F(A_j\odot X)\) in the free \(K[X]\)-algebra \(E[X]\) of rank \(t\). Each multiplication uses the precomputed \(K\)-structure constants of \(E\). Form the \(t\)-by-\(t\) matrix of multiplication by this element. Its determinant is \(P_j(X)\), because over an algebraic closure the separable scalar extension splits into the \(t\) conjugate factors. The resulting circuit over \(K\) has size polynomial in \(s,N,t,r\) and degree at most \(td\), with no divisions. In particular the input weights \(X\) may themselves lie outside \(K\). Taking norms of just one valid conjugate tuple can fail when different outputs vanish at different conjugates. The simultaneous choice makes each transversal of conjugates valid. [Division-free determinant circuits](https://www.sciencedirect.com/science/article/pii/0020019084900188)

Over characteristic zero with integral \(c_W\), good weights can be taken from the nonzero integers \(1,\ldots,2\Delta+1\) by the same grid bound. They have polynomial bit length. Each output then has degree at most \(d\).

## The topology forces \(D+1\) outputs for bipartite matching

Let \(S=K[X_e:e\in E(G)]\) and let \(I\) be the squarefree monomial ideal generated by \(X_M\) for perfect matchings \(M\). A list of \(r_0\) polynomials with the required common zero set over the algebraic closure generates \(I\) up to radical after base change. Local cohomology is supported in degrees at most \(r_0\) by the Čech complex on those equations. For squarefree monomial ideals its largest nonzero degree equals \(\operatorname{pd}_S(S/I)\), by Lyubeznik's theorem. [Lyubeznik's bound as recalled by Kimura, Terai and Yoshida](https://www2.math.ethz.ch/EMIS/journals/JACO/Volume29_3/710q6pm63r267k05.fulltext.pdf#page=2)

The lattice of least common multiples of the \(X_M\) consists of their support unions, together with an empty bottom element. It is the face lattice of the bipartite perfect-matching polytope \(P_G\). For the complete graph this is the Birkhoff face correspondence described by Beniamini and Nisan. For any \(G\), intersect the complete polytope with the coordinate hyperplanes for the deleted edges, obtaining one face. Equivalently, the description by row and column equalities and nonnegative coordinates makes every face determined by its allowed support. Its vertices are the matching incidence vectors in that support. [Beniamini and Nisan, Theorem 3.11](https://arxiv.org/pdf/2001.07642#page=12)

Write \(D=\dim P_G\) and \(\omega\) for the top monomial, the product of all edges that occur in any matching. For \(D\ge1\), the proper open interval below \(\omega\) has order complex the barycentric subdivision of the boundary of \(P_G\). Its reduced homology in degree \(D-1\) is one-dimensional over every field. The Gasharov–Peeva–Welker lcm-lattice formula yields \(\beta_{D+1,\omega}(S/I)=1\). Hence \(r_0\ge D+1\). For \(D=0\) the unique matching monomial gives the same conclusion directly. The argument also applies to any support antichain for which every face of its witness polytope is specified by coordinate zeros. [Gasharov, Peeva and Welker, Theorem 2.1](https://www.intlpress.com/site/pub/files/_fulltext/journals/mrl/1999/0006/0005/MRL-1999-0006-0005-a005.pdf#page=3)

On the surviving \(e\) edges of \(G\), the matching polytope has one equality per vertex. In a linear dependence of these \(v\) rows, the coefficients on the endpoints of every edge sum to zero. This gives exactly one degree of freedom per connected component, so the equality rank is \(v-c\). Averaging the matching incidence vectors gives a point positive on every surviving edge and thus relatively interior to the nonnegativity region. No extra equality lowers the dimension. Therefore \(D=e-v+c\), proving the stated optimum. The assumption that the polynomials are small was unnecessary for the lower bound.

There is an elementary upper bound on the output count alone. For each face dimension, sum \(X_U\) over the support unions \(U\) of faces of that dimension. On a positive input, among the surviving face supports there is a unique maximal union. At its dimension the sum has exactly one surviving monomial, hence is nonzero. The dimension-zero output is the permanent itself for \(G=K_{n,n}\). The norm construction attains the same number of outputs using small circuits and makes this hard dimension-zero sum unnecessary.

## The adaptive zero-test model

For an affine finite-type algebra \(A\) over an algebraically closed field, let \(\operatorname{cd}_A(I)\) be the largest index of nonzero local cohomology with support in \(V(I)\), using \(-\infty\) if all vanish. A deterministic decision tree that decides membership in \(V(I)\) by polynomial zero tests has worst-case depth at least \(\operatorname{cd}_A(I)\). The degree and cost of forming the test polynomials can be arbitrary.

The assertion follows by induction on the depth. At depth zero the support is empty or all of the spectrum, since equality of closed loci on the closed points determines the radical in an affine finite-type algebra over an algebraically closed field. These two cases have cohomological dimension at most zero. If the first test is \(f=0\), the two branches live over \(A/(f)\) and \(A_f\). With a remaining depth bound \(s\), induction bounds the cohomological dimensions of the corresponding image ideals by \(s\).

To use the closed branch, first note that \(H_I^i(M)=0\) for \(i>s\) and every \(A/(f)\)-module \(M\). Its Čech complex is the complex for the image of \(I\) over \(A/(f)\). Vanishing for the coefficient ring implies vanishing for all modules by dimension shifting. From a surjection from a free module, the long exact sequence injects \(H_I^i(M)\) into a cohomology group of degree \(i+1\) of its kernel. Repeat until the degree exceeds the Čech length. The same vanishing holds for any \(f\)-power torsion \(A\)-module by filtering its submodules killed by \(f^k\) into \(A/(f)\)-modules and taking their filtered colimit.

The two-term Čech complex for \(f\) has \(f\)-power torsion cohomology in degrees zero and one. Tensor it with the Čech complex for \(I\). Taking the \(f\)-cohomology first gives a spectral sequence with groups \(H_I^i(H_{(f)}^j(A))\) that vanish for \(i>s\) or \(j>1\). Thus \(H_{I+(f)}^k(A)=0\) for \(k>s+1\). The open branch gives \(H_{I A_f}^k(A_f)=0\) for \(k>s\). The Čech localization sequence
\[
H_{I+(f)}^k(A)\ \longrightarrow\ H_I^k(A)\
 \longrightarrow\ H_{I A_f}^k(A_f)
\]
now proves \(H_I^k(A)=0\) for \(k>s+1\), closing the induction. Rational tests defined everywhere on their branch domain are covered by testing the numerator. [Local cohomology and Čech complexes](https://stacks.math.columbia.edu/download/local-cohomology.pdf)

For the matching ideal its cohomological dimension equals \(D+1\), by the Betti lower bound and the explicit list of \(D+1\) equations. Testing that list one output at a time attains the adaptive lower bound. This exact lower bound uses all algebraic extension inputs. On the fixed finite grid \(K^N\) alone one can use the single polynomial \(1-\prod_j(1-P_j^{Q-1})\) when \(|K|=Q\).

The fixed-output result sharpens the polynomial list in [universal witness support](universal-witness-support-and-square-probes.md) for the task of detecting a nonzero witness. That earlier list also gives nonadaptive witness recovery. Computing the unsigned sum of witness monomials still requires a different argument.

Lean checks the row-column determinant scaling, the invariance of a product whose factors are permuted by a coefficient automorphism, and the equivalence between a successful product test and success for all conjugate transversals. The geometric degree bound and its application, the homological lower bound and the adaptive argument are written proofs. [Lean](NormDetectorTransversals.lean) · [Axiom audit](norm-detector-transversals-audit.log)
