# A query barrier for normalization by coordinate evaluations

Fix \(1\le t\le d/8\) and \(d\le N/8\). Consider a linear extraction scheme independent of the input circuit, of the form
\[
 P\ \longmapsto\ [\deg=d]\sum_{\ell=1}^T A_\ell(X)P(\xi_{\ell,1},\dots,\xi_{\ell,N}),
 \qquad
 \xi_{\ell,i}\in\{0,1,X_i\},
\]
with arbitrary polynomial multipliers \(A_\ell\). The desired output is the squarefree normalization of the minimum support layer on all formal polynomials with support size at least \(d\), having at most \(t\) distinct repeated variables in each monomial of support size \(d\). Then
\[
 T\ \ge\ \frac12\left(\frac d{8t}\right)^t.
\]
This includes the linear coordinate-evaluation construction in [minimum witness extraction](minimal-witness-arithmetic-lift.md). For \(d=\Theta(N)\) in the stated range, it shows that fixed coordinate queries and arbitrary multipliers already cost \((N/O(t))^t\). No lower bound on algorithms that use the circuit's internal syntax follows. The statement also leaves room between \(d\) and \(N\) in sparse minimum-support regimes.

## Ranks for fixed repeated variables

Over any field use the test monomials
\[
 P_{W,R}=\prod_{i\in W\setminus R}X_i\prod_{i\in R}X_i^{d+1}
 \quad (R\subseteq W,\ |R|=t,\ |W|=d).
\]
For each fixed \(R\), the required output vectors on these monomials are the distinct degree-\(d\) squarefree monomials with supports \(W\supseteq R\). The matrix of this linear map has rank \(K=\binom{N-t}{d-t}\).

In one evaluation let \(J\) be the coordinates pinned to one, \(j=|J|\), and \(F\) the set of free coordinates. If \(R\not\subseteq J\), this evaluator contributes zero to degree \(d\) for all monomials in the fixed-\(R\) block. A repeated variable pinned to zero kills the term, and a free repeated variable has degree \(d+1\) before polynomial multiplication. For \(R\subseteq J\), any nonzero evaluated monomial is \(\prod_{i\in W\cap F}X_i\) of degree at most \(d-t\). The rank of the evaluator, after any fixed multiplier and degree projection, is at most
\[
 \sum_{r=0}^{d-t}\binom{N-j}{r}.
\]
This count permits ignoring any zero pins. Sum the rank inequalities for the extraction over all blocks \(R\). Rank subadditivity now gives
\[
 \binom Nt K\ \le\
 \sum_{\ell=1}^T \binom{j_\ell}{t}\sum_{r=0}^{d-t}\binom{N-j_\ell}{r}.
\]
The use of separate fixed-\(R\) rank bounds is needed, since different \(R\)'s for the same \(W\) have the same desired output.

## Bounding the contribution of one evaluation

Put \(u=d-t\). For \(t\le j\le N/2\), ratios of successive binomial terms give \(\sum_{r\le u}\binom{N-j}r\le2\binom{N-j}{u}\), since \(N-j\ge4d\). Dividing the term with this \(j\) by \(\binom Nt K\) gives at most
\[
 2(j/N)^t\exp(-u(j-t)/N)
 \ \le\ 2e^{ut/N}\big(t/(eu)\big)^t
 \ \le\ 2(t/d)^t.
\]
The first inequality uses the two binomial products, and the second maximizes \(x^t e^{-ux}\). The last inequality follows from \(u\ge7d/8\) and \(d/N\le1/8\).

If \(j>N/2\), replace the sum of binomials by its value at \(j_0=\lfloor N/2\rfloor\) and use \(\binom jt/\binom Nt\le1\). The resulting ratio is at most \(2\exp(-u(j_0-t)/N)\le 2e^{-d/3}\). Since \(t>0\), the hypotheses imply \(d\ge8\) and \(N\ge64\), which suffice for this last numerical inequality. The function \(a\log(1/(8a))\) on \(0<a\le1/8\) is at most \(1/(8e)\), so \(e^{-d/3}\le(8t/d)^t\). A term with \(j<t\) has no effect. Thus each summand in the rank inequality is at most \(2(8t/d)^t\binom Nt K\), proving the claimed lower bound.
