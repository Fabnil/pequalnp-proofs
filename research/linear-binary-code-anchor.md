# Binary coded anchors of linear order in every fixed characteristic

Fix a finite field \(F=\mathbb F_q\) of characteristic \(p\). Given a requested rank \(a_0\ge1\), let \(\ell\) be the least positive integer for which
\[
a=\binom{\ell+p-2}{p-1}\ge a_0.
\]
There is a constant \(C_p\) such that for any prescribed integer \(M\ge C_p a\) one can deterministically construct a binary square matrix of order \(M\) and rank exactly \(a\) over \(F\) in time polynomial in \(M\). Both its row and its column space have minimum nonzero Hamming weight at least \(M/(4p)\). Its entries depend on the characteristic. Rank and the distance guarantee hold over every extension of its prime field, including the chosen \(F\).

The adjacent binomial values differ by \(\binom{\ell+p-3}{p-2}\) for \(\ell>1\). In particular \(a-a_0=O_p(a_0^{1-1/(p-1)})\) as \(a_0\) grows. For \(p=2\), \(a=a_0\) exactly.

## Pole orders with distinct multiset sums

Put \(d=p-1\). Choose \(\ell\) nonnegative integers \(w_1,\ldots,w_\ell\) such that each sum of exactly \(d\) of them, with repetitions, determines its multiset. When \(d=1\), take \(w_j=j\). Otherwise take a power of two \(b'\) between \(\ell\) and \(2\ell\), at least two. Work in \(\mathbb F_{(b')^d}\), choose a primitive element \(\theta\), and take \(\ell\) distinct \(z_j\in\mathbb F_{b'}\). The elements \(\theta+z_j\) are nonzero, since \(\theta\) has degree \(d\) over the subfield. Use their discrete logarithms \(w_j\) in the primitive basis. An equality of sums implies equality of products of \(d\) terms \(\theta+z_j\). The two monic products of \(T+z_j\) then differ by a polynomial of degree less than \(d\) vanishing at \(\theta\). They coincide, which gives the multiset property. The field size is \(O_p(\ell^d)\), so finding a primitive element and enumerating its powers are polynomial-time operations even by exhaustive search in that field. In particular \(w_{\max}=O_p(\ell^d)=O_p(a)\). [Bose and Chowla](https://repository.ias.ac.in/8578/)

## Many evaluations with low pole degree

Fix a power \(b\) of \(p\) with \(b-1\ge8d\), and let \(K=\mathbb F_{b^2}\) have order \(Q=b^2\). At tower level \(j\ge1\), the Garcia–Stichtenoth tower over \(K\) has an explicitly listed set of \(n=b^j(b-1)\) rational places, a rational place \(P_\infty\) outside that set, and genus at most the integer \(G=b^j\). Choose the first level with \(n\ge\max(a,8d\,w_{\max})\). Successive listed sizes grow by the fixed factor \(b\), so \(n=O_p(a)\). This choice gives
\[
d(2G+w_{\max})\le 3n/8.
\]
The listed rational places are given by recursively enumerating the solutions of the tower equation over the fixed field. [Garcia and Stichtenoth](https://doi.org/10.1006/JNTH.1996.0147) · [Explicit evaluation places and genus formulas, Section 5.2](https://zeyuguo.bitbucket.io/papers/BTT.pdf#page=26)

For each \(i\), take \(f_i\) with exact pole order \(k_i=2G+w_i\) at \(P_\infty\) and no pole elsewhere. Such a function exists because Riemann–Roch gives a dimension increase of one from \(L((k_i-1)P_\infty)\) to \(L(k_iP_\infty)\) for \(k_i\ge2g\). To extract it algorithmically, compute bases for these two spaces and evaluate the basis vectors at the \(n\) listed rational places. Evaluation is injective on \(L(k_iP_\infty)\) because \(k_i<n\). Gaussian elimination finds a vector of the larger basis outside the span of the smaller evaluated basis. It gives the desired \(f_i\) directly by its evaluation values. The tower's polynomial-time one-point Riemann–Roch and evaluation algorithms suffice for these computations. [Shum, Aleshnikov, Kumar, Stichtenoth and Deolalikar](https://doi.org/10.1109/18.945244) · [Basis and evaluation formulation, Theorem 5.5](https://zeyuguo.bitbucket.io/papers/BTT.pdf#page=26)

Whenever \(G_0(U_1,\ldots,U_\ell)\) is a nonzero homogeneous polynomial of degree \(d\) over \(\mathbb F_p\), the function \(G_0(f_1,\ldots,f_\ell)\) is nonzero. Its distinct monomials have distinct pole orders \(2dG+\sum_i e_i w_i\), where \(\sum_i e_i=d\). The monomial of largest order cannot cancel. This function has at most \(d(2G+w_{\max})\) rational zeros, since the degree of its zero divisor equals that of its pole divisor. It therefore evaluates nonzero at more than half of the listed places.

## Binary matrix and prescribed order

At every listed place \(P\) and for every \(y\in K\), set \(u_i(P,y)=\operatorname{Tr}_{K/\mathbb F_p}(y f_i(P))\). Let \(E\) be the evaluation matrix of the \(a\) degree-\(d\) monomials in these values, with \(M_0=nQ\) rows indexed by \((P,y)\). For each \(G_0\) above and each place where \(G_0(f_1(P),\ldots,f_\ell(P))\ne0\), the polynomial in \(y\) obtained from \(G_0(u_1(P,y),\ldots,u_\ell(P,y))\) is nonzero. Its coefficient of \(y^d\) is exactly \(G_0(f_1(P),\ldots,f_\ell(P))\), since every factor in a degree-\(d\) monomial must use the linear trace term to produce this power. Its degree is at most \(dQ/p=Q-Q/p\). Thus it is nonzero for at least \(Q/p\) values of \(y\). This proves that \(E\) is injective and its column-space distance is at least \(M_0/(2p)\).

For two pairs indexing rows, define the anchor entry by
\[
J_{(P,y),(P',y')}=[u(P,y)\cdot u(P',y')\ne0]
                 =(u(P,y)\cdot u(P',y'))^{p-1}
\]
over \(\mathbb F_p\). This is a binary matrix. The expansion is \(J=E\Lambda E^{\mathsf T}\), where \(\Lambda\) is diagonal with a nonzero multinomial coefficient for each of the \(a\) monomials. All these coefficients are units because the factorial arguments are below \(p\). Hence \(J\) has rank \(a\), and both factor spaces are the corresponding evaluation code. Over \(F\) the rank is unchanged. A nonzero extension-field codeword has a nonzero prime-field component in an \(\mathbb F_p\)-basis of \(F\), so its support contains that component's support and the distance lower bound persists.

The order \(M_0=nQ\) is at most \(C_p a\) for a fixed constant \(C_p\). For any prescribed \(M\ge M_0\), duplicate the rows and columns to order \(M\), using either \(\lfloor M/M_0\rfloor\) or \(\lceil M/M_0\rceil\) repeats of each original index. Duplication preserves rank and multiplies each nonzero codeword's weight by at least \(\lfloor M/M_0\rfloor\). Since \(M\ge M_0\), the new distance is at least \(M/(4p)\). All field parameters other than the tower level and the Bose–Chowla auxiliary field are fixed. The exponent search, evaluation matrices, anchor entries, and duplication can therefore be computed in time polynomial in \(M\).

This anchor gives the two-sided distance input for the cheap-row rank reduction with order proportional to rank. [Earlier square-root-rank reduction](deterministic-binary-exact-padding.md)
