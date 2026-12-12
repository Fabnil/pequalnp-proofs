# Low-rank agreement with Cauchy matrices

Let \(p_1,\ldots,p_m,q_1,\ldots,q_n\) be distinct real numbers. Write \(C_{ij}=1/(p_i-q_j)\). For a real matrix \(M\), its agreement graph with \(C\) has an edge \((i,j)\) when \(C_{ij}=M_{ij}\). All statements apply to rational data as well.

## Exact rank-one incidence realization

Consider distinct nonvertical affine lines \(Y=a_i+s_i X\) and distinct points \((x_j,y_j)\) over \(\mathbb Q\). There exist nonnegative integers \(t\le n+m^2\) and \(u\le m+n^2+mn\) such that

\[
p_i=a_i+s_i t,\quad q_j=y_j+u(x_j-t),\quad
f_i=\frac{-1}{s_i+u},\quad g_j=\frac{1}{x_j-t}
\]

have distinct, disjoint pole lists and nonzero factors. The agreement graph of \(C\) and \(fg^\top\) is exactly the given incidence graph.

To choose \(t\), exclude all \(x_j\) and all intersections of nonparallel pairs of lines. Equality \(p_i=p_k\) for distinct lines either requires the excluded intersection abscissa or, for parallel lines, forces identical intercepts. With \(t\) fixed, exclude from \(u\) all \(-s_i\), all \((y_k-y_j)/(x_j-x_k)\) for \(x_j\ne x_k\), and all \((p_i-y_j)/(x_j-t)\). The middle exclusions give injectivity of \(q\) when point abscissas differ, and distinct points sharing an abscissa have distinct ordinates. The last exclusions give disjoint pole lists. Each parameter range has at least one more integer than the number of excluded values. The agreeing entries are exactly those where

\[
p_i-q_j=-(s_i+u)(x_j-t)
\quad\Longleftrightarrow\quad y_j=a_i+s_i x_j.
\]

The [Lean realization theorem](BoundedCauchyAgreement.lean) checks the bounds, pole conditions, explicit formulas, and equivalence. The finite choice proof justifies scanning the indicated integer ranges in a uniform rational algorithm. A forbidden-value table has \(O(m^2+n^2+mn)\) entries. Each value uses a constant number of rational operations on input coordinates and integers with \(O(\log(m+n+2))\) bits, so the algorithm takes polynomial time in the total binary size of explicit input. Clearing denominators of both pole lists with a common positive integer \(L\) gives integer poles and factors \(f/L,g\) at polynomial bit cost. For integer geometry the displayed poles are already integers.

Conversely, take a rank-one factorization \(M_{ij}=f_i g_j\), omitting rows or columns with zero factor as they have no agreements. Use lines \(Y=p_i-X/f_i\) and points \((1/g_j,q_j)\). Lines are distinct by their intercepts, points by their ordinates, and incidence is exactly agreement. The Szemerédi–Trotter theorem then gives \(O((mn)^{2/3}+m+n)\) agreements. [Dvir, Incidence Theorems and Their Applications, Theorem 2.1.1](https://www.cs.princeton.edu/~zdvir/papers/Dvir-survey.pdf#page=10).


For the matching lower bound in every rectangle, let \(P=n>0\) and \(H=m>0\) be the point and line budgets. In the regime \(H\le P^2\) and \(P\le H^2\), let

\[
x=(P^2/H)^{1/3},\qquad a_0=(H^2/P)^{1/3},\qquad b_0=(PH)^{1/3}.
\]

All three quantities are at least one, and \(x a_0=b_0\), \(x b_0=P\), \(a_0 b_0=H\). Set \(w=\max(1,\lfloor x/2\rfloor)\), \(a=\lfloor a_0\rfloor\), and \(b=\lfloor b_0\rfloor\). Take lines with slopes \(1,\ldots,a\) and intercepts \(1,\ldots,b\), and all points with abscissas \(0,\ldots,w-1\) and ordinates \(1,\ldots,a(w-1)+b\). This uses \(ab\le H\) lines. For \(w=1\), the point count is \(b\le b_0\le P\). For \(w\ge 2\), the point count is at most \((x/2)(b_0/2+b_0)=3P/4\). Every line gives \(w\) incidences. The floor bounds \(w\ge x/4\), \(a\ge a_0/2\), \(b\ge b_0/2\) give \(wab\ge(PH)^{2/3}/16\). Add distinct lines or points to fill the budgets and apply the exact realization. Input coordinates and realized integer poles have polynomial magnitude in \(P+H\).

For any poles a rank-one matrix can match a whole row or a whole column, giving at least \(\max(P,H)\) agreements. Outside the middle regime this already dominates \((PH)^{2/3}\). Combining the bounds, the maximum over rational pole configurations and rank-one matrices is \(\Theta((mn)^{2/3}+m+n)\). The [uniform Lean file](UniformCauchyAgreement.lean) checks the middle-regime bound. It uses bounded integer cube roots, explicit embeddings that pad the grid to exact dimensions, an injection of grid incidences into the agreement set, and the rational realization. The Lean theorem `CauchyAgreement.uniform_rank_one_agreements` proves that for every positive \(m,n\) one factorization works for all integers \(t\) with \(t^3\le(mn)^2\). Its number \(A\) of agreements satisfies \((t+m+n)^3\le5832A^3\). It selects either the grid or a rank-one matrix agreeing with a whole row and a whole column.

## Fixed-rank bound

For every fixed \(r\ge 2\) and \(\varepsilon>0\), the number of agreements with any rank-at-most-\(r\) real matrix is

\[
O_{r,\varepsilon}\!\left(m^{\frac{r+1}{r+2}+\varepsilon}n^{\frac{r+1}{r+2}}+m+n\right).
\]

The same holds with \(m,n\) interchanged. When \(m=n=N\) and \(r=2\), this gives \(O_\varepsilon(N^{3/2+\varepsilon})\) agreements, so lowering to rank at most two requires at least \(N^2-O_\varepsilon(N^{3/2+\varepsilon})\) changes. Generic \(K_{3,3}\)-freeness gives an agreement upper bound of order \(N^{5/3}\).

To prove the fixed-rank bound, factor \(M_{ij}=A_i\cdot B_j\) with \(A_i,B_j\in\mathbb R^r\). Use the distinct vertex coordinates \((p_i,A_i)\) and \((q_j,B_j)\) in \(\mathbb R^{r+1}\). The edge test is the single cubic equation \((p_i-q_j)(A_i\cdot B_j)=1\), equivalently two weak polynomial inequalities. A complete \((r+1)\)-by-\((r+1)\) agreement submatrix would force that Cauchy minor to have rank at most \(r\). Every square Cauchy minor is nonsingular. Indeed, a vanishing linear combination of \(k\) selected columns at \(k\) selected row poles gives \(k\) roots of \(P(X)=\sum_j b_j\prod_{h\ne j}(X-q_h)\), a polynomial of degree at most \(k-1\). It vanishes identically. Evaluating at the selected \(q_j\) forces every coefficient \(b_j=0\) because the column poles are distinct. The agreement graph is therefore a \(K_{r+1,r+1}\)-free semi-algebraic graph of constant description complexity. Apply Theorem 1.1(3) with \(d_1=d_2=r+1\). Its exponent before \(\varepsilon\) is \((r+1)r/((r+1)^2-1)=(r+1)/(r+2)\). [Fox, Pach, Sheffer, Suk and Zahl, A semi-algebraic version of Zarankiewicz’s problem](https://arxiv.org/pdf/1407.5705#page=2).

The incidence estimates and the nonsingularity argument are textual. The constant depends on \(r\), and the estimate applies at fixed rank. Spielman’s Cauchy rigidity theorem addresses varying rank by exploiting all-minors nonsingularity. [Spielman, A Remark on Matrix Rigidity](https://cs-www.cs.yale.edu/homes/spielman/PAPERS/rigid.pdf).

## Explicit Cauchy family whose rank-one agreement graphs are forests

For every \(m,n>0\), there are distinct integer poles of \(O(mn)\) bits for which every rank-one agreement graph is a forest. For these poles every bipartite forest with the given vertex sets is achievable as an exact agreement graph over \(\mathbb Q\). The maximum number of agreements is exactly \(m+n-1\), and the rank-one rigidity is \((m-1)(n-1)\).

For \(0\le i<m\), \(0\le j<n\), take \(p_i=2^{ni}\), \(q_j=2^{nm+j+1}\) and write \(d_{ij}=nm+j+1-ni\). The positive exponents \(d_{ij}\) are pairwise distinct because two different \(j\) differ by less than \(n\), and the row offsets are distinct multiples of \(n\). The pole lists are distinct and disjoint. The difference \(q_j-p_i=q_j(1-2^{-d_{ij}})\) has a column factor and a normalized factor indexed by the edge.

Two different finite sets of positive exponents \(D,E\) have different products of \(1-2^{-d}\). Cancel shared positive factors and, exchanging the sets as necessary, put the least remaining exponent \(d\) in \(D\). The product for \(D\) is at most \(1-2^{-d}\). The product for \(E\) is at least \(1-\sum_{e\in E}2^{-e}\) by induction on the number of factors, and this is strictly above \(1-2^{-d}\) by the finite geometric-tail bound.

For any simple cycle of agreeing entries in a rank-one factorization, each row and column factor occurs once in the product over either alternating set of edges. Equality of the products of Cauchy entries therefore forces equality of the products of pole differences. Cancel the common column factors \(q_j\). The alternating edge sets have distinct exponent sets, which contradicts the preceding product comparison. The argument also applies when the rank-one product uses real scalars. For algebraically independent poles the same cycle obstruction follows because the two products of distinct linear factors are different polynomials.

Given a forest, assign nonzero rational row and column factors by choosing one root factor in each component and propagating the requirements \(f_i g_j=C_{ij}\) along its edges. Any extra agreement within a component would close a cycle. Multiply row factors by a component-specific nonzero scale and divide column factors by the same scale. Each potential extra agreement between components excludes one ratio of two scales. Choose the scales successively avoiding finitely many values. The resulting exact agreement graph is the prescribed forest. For the equality of the maximum, propagation along an arbitrary spanning tree suffices.

A second construction uses a private prime \(\lambda_{ij}>2\) for edge \((i,j)\). Modulo that prime prescribe \(p_i=q_j=0\), other row poles equal to one, and other column poles equal to two. Choose separate row and column intervals for the CRT lifts. Each prime then divides only its designated pole difference. An equality of alternating products would have one side zero modulo the private prime of a cycle edge and the other nonzero. Lean checks the [private-prime obstruction for two matchings](PrivatePrimeCycle.lean) and the [distinction of finite dyadic products](DyadicProducts.lean). The pole constructions and the graph characterization above are textual.
