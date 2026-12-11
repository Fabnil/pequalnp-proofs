# Exact small decision lifts with hard minimum witness layers

For an arithmetic polynomial \(P\), let \(\operatorname{ml}(P)\) denote the unique multilinear polynomial with the same values on the Boolean cube. There are polynomial-size, polynomial-total-degree, division-free arithmetic decision lifts over each fixed prime field with all of the following properties.

1. Each lift is exactly \(0\) or \(1\) as required by its decision predicate on every Boolean input.
2. Every formal monomial with a nonzero coefficient has support containing an actual positive witness.
3. The least-degree nonzero homogeneous part of \(\operatorname{ml}(P)\) has superpolynomial arithmetic circuit complexity, with the quantitative exponent \(4/3\) on a logarithmic scale inherited from permanent or Hamiltonian cycle.

For fixed odd characteristic use bipartite perfect matching. In characteristic two use fixed-size edge cover, with size \(k=\lceil3n/4\rceil\) on \(n\) vertices. The circuits are nonuniform. The accepted supports all contain witnesses of one fixed minimum size. Hrubeš established hardness of multilinearization on the full Boolean cube, including for small monotone CNFs. Here the hard homogeneous layer is specifically the minimum witness layer of a formally sound lift. These examples strengthen the minimum-slice example in [Arithmetic extraction from minimum Boolean witnesses](minimal-witness-arithmetic-lift.md). They show that a generic polynomial-overhead extraction cannot follow from formal support soundness, bounded total degree and full Boolean correctness together.

## Bipartite perfect matching in odd characteristic

Work over \(\mathbb F_p\) for fixed odd prime \(p\). Let an extension field \(E=\mathbb F_{p^e}\) have size at least \(2n\), with \(e=O_p(\log(n+2))\). For a fixed matching-positive \(n\times n\) input \(x\), the determinant
\[
\det\bigl(w_{ij}x_{ij}\bigr)
\]
is a nonzero polynomial of total degree \(n\) in the weights \(w_{ij}\). Distinct perfect matchings use distinct monomials with nonzero coefficients. Its nonvanishing probability under independent uniform weights is at least \(1/2\) by Schwartz–Zippel. This is the usual determinant test for bipartite matching. [Lovász, *Singular Spaces of Matrices and Their Application in Combinatorics*](https://lovasz.web.elte.hu/morepapers/singular.pdf#page=7)

With \(N=n^2\) edge variables, choose \(J=N+1\) weight arrays independently. The probability that some matching-positive Boolean graph fails all \(J\) trials is at most \(2^N 2^{-J}<1\). Fix a successful list as circuit constants. For the \(j\)-th array take the formal polynomial determinant with the edge variables \(X\) still undetermined. In a fixed \(\mathbb F_p\)-basis of \(E\), write its \(e\) coordinate polynomials as \(D_{j,\ell}(X)\). These are homogeneous of degree \(n\) when nonzero, and every monomial in each lies on a perfect matching. A division-free determinant circuit over \(E\) gives a circuit for all coordinates over \(\mathbb F_p\), by using a fixed multiplication table on \(e\)-vectors. This is polynomial overhead. [Berkowitz, *On Computing the Determinant in Small Parallel Time*](https://www.sciencedirect.com/science/article/pii/0020019084900188)

Now use
\[
P(X)=1-\prod_{j=1}^{J}\prod_{\ell=1}^{e}\bigl(1-D_{j,\ell}(X)^{p-1}\bigr).
\]
At a Boolean input all coordinates belong to \(\mathbb F_p\). Fermat's identity gives exactly the OR of their nonzero events. The output is perfect-matching decision on the whole cube. In the formal expansion the constant cancels. Every remaining term comes from products of the \(D_{j,\ell}\), whose supports are unions of perfect matchings. The total degree is at most \((p-1)neJ=O_p(n^3\log(n+2))\), and the circuit size is polynomial in \(n\).

On a support of size \(n\), the decision is one exactly for a perfect matching, and on smaller supports it is zero. Hence \([\deg=n]\operatorname{ml}(P)=\operatorname{perm}_n\).

The lift can also be chosen with individual exponent exactly two on every minimum-support monomial. Let \(D(X)=\det(X)\). Let \(B(X)\) be the small threshold polynomial for at least \(n+1\) present edges, obtained by the coefficient construction below. It vanishes formally after restricting to any support of at most \(n\) edges. Replace \(P\) by
\[
P_{\mathrm{sq}}(X)=D(X)^2+B(X)\bigl(P(X)-D(X)^2\bigr).
\]
When at most \(n\) edges are present, \(D(X)^2\) already gives the correct Boolean decision, as a matching then has a unique determinant term of value \(1\) or \(-1\). At every other Boolean point \(B=1\), and the old decision lift gives the value. Every term of \(D^2\) has support containing a matching, and the other terms retain this property after multiplication by \(B\). On a fixed matching face the correction vanishes identically. The remaining \(D^2\) is exactly the square of the matching monomial. Thus the formal support and degree conditions survive, with exponent two in every variable of every minimum-support monomial.

## Fixed-size edge cover in characteristic two

For an undirected graph with no isolated vertex, the minimum size of an edge cover is \(n-\nu\), where \(\nu\) is the maximum matching size. Starting from a maximum matching, the unmatched vertices are independent. Choosing one incident edge for each of them gives a cover of size \(n-\nu\). Conversely, an inclusion-minimal edge cover is a union of stars, as an edge with both endpoints of degree at least two could be deleted. One matching edge from each star gives a matching of size at least \(n\) minus the size of the original cover. It follows that a graph contains a cover of exactly \(k\) edges if and only if it has at least \(k\) edges, has no isolated vertex, and has a matching of size at least \(s=n-k\). Extra edges can extend a smaller cover to size \(k\).

The first condition already has a small multilinear lift. For \(N=\binom n2\) variables use the sum of coefficients of \(T^h\), \(h\ge k\), in
\[
\prod_e\bigl((1-X_e)+T X_e\bigr).
\]
Each Boolean input gives precisely \(T^{|x|}\). This also vanishes formally on every support of fewer than \(k\) available edges, since a term of \(T\)-degree \(h\) chooses \(h\) distinct edge variables. An \(O(N^2)\) dynamic program of additions and multiplications computes all coefficients. The second condition has the lift \(\prod_v(1-\prod_{e\ni v}(1-X_e))\), which vanishes formally wherever one vertex is isolated.

For the third condition, use the alternating Tutte matrix \(T(wX)\) with pair entries \(w_{ij}X_{ij}\) and \(-w_{ij}X_{ij}\), and zero diagonal. For \(s>0\), take an independent random \(2s\times n\) matrix \(A\) and random weights \(w\) over \(E=\mathbb F_{2^e}\) of size at least \(12n\). At a Boolean input \(x\), examine
\[
\det\bigl(A T(wx) A^\top\bigr).
\]
If a graph has a matching of size \(s\), choose just those matching edges to have weight one, and choose \(A\) to select their endpoints. This gives a nonsingular alternating matrix made of \(2\times 2\) blocks, so the polynomial in \(A,w\) is nonzero. Its total degree in \(A,w\) is at most \(6s\). If the graph has no such matching, then its alternating matrix has rank less than \(2s\) even over the rational function field in its edge variables. To see this, every alternating matrix of rank \(r\) has a nonsingular principal \(r\times r\) submatrix, by elimination on a nonzero alternating pair. The determinant of an even principal alternating submatrix is its Pfaffian squared, and a nonzero Pfaffian term requires a matching on all of its vertices. The Pfaffian identity holds in characteristic two by its polynomial identity over the integers. Thus every compressed determinant vanishes formally after setting all edges outside a matching-negative support to zero. For \(s=0\) use the constant one.

As for bipartite perfect matching, hardwire \(N+1\) independent successful trials by Schwartz–Zippel and the union bound. Expand their symbolic determinants in a fixed binary basis of the extension field. Combine the coordinates by the Boolean OR lift \(1-\prod_i(1-D_i)\). This is the exact matching-threshold test on all Boolean inputs and retains formal vanishing on any matching-negative support. With \(e=O(\log(n+2))\) its formal total degree is \(O(n^3\log(n+2))\), since each symbolic determinant after hardwiring has degree at most \(2s\) in the edge variables. All circuits are of polynomial size.

Multiply the three lifts. On every rejecting support one factor vanishes formally, and the output on every Boolean input is the exact fixed-size edge-cover decision. Consequently every nonzero formal monomial support contains a cover of size \(k\). The degree-\(k\) layer after multilinearization is exactly the sum of the monomials of the \(k\)-edge covers. For \(k=\lceil3n/4\rceil\), this is Hrubeš's VNP-complete edge-cover family over characteristic two. The completeness reductions are polynomial projections, so a polynomial-overhead extraction here would contradict the Hamiltonian-cycle arithmetic lower bound. Its quantitative bound transfers along the sequence of projected orders, which are polynomial in the Hamiltonian-cycle order. Lean already verifies the finite equality of the minimum-support coefficients with Boolean evaluations. The determinant test, probability, formal support and signed circuit construction above are written proofs. [Hrubeš, *On Hardness of Multilinearization*, Theorem 13](https://users.math.cas.cz/~hrubes/PDFs/Mult.pdf#page=10) · [Arithmetic lower bounds](https://hexagonmath.org/pdf/2611.00954v1#page=2) · [Lean minimum layer](WitnessMultiplicity.lean)
