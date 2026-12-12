# Distinct clauses for depth-three circuits on uniform positive sets

Let \(S\ne\varnothing\) be a set of \(n\)-bit words. Suppose every one-bit
neighbor of a word of \(S\) lies outside \(S\), and the uniform distribution
on \(S\) is \(t\)-wise uniform. An exact OR of CNFs for \(S\) has \(M\)
middle gates and \(B\) **distinct** clauses across all middle gates.
Clauses have unrestricted width and may be shared arbitrarily.

For integers \(k\ge4\), \(q\ge0\), \(kq\le n\), we obtain
\[
 |S|2^q\le M2^n
 \quad\text{or}\quad
 n2^k\le kB
 \qquad(t\ge k+4).
\]
With \(t\ge k\), the second alternative holds with \(8kB\).
The elementary proof gives the second alternative \(kB\)
for \(k\ge3\) whenever \(n(n+2)2^k\le 2k2^t\).
The hypotheses concern the truth set. Circuit clauses can involve
coordinates from any positions.

The earlier [Desk theorem for binary kernels](https://opengoat.com/c/pnp/t/506458722970d0d9db1a4d2e42a38fdbe74aa4f68dc4ec80abfaf4acee7951ae.json)
has the same middle bound for a full-rank parity-check matrix
of rank \(r\), and gives \(n2^k\le 2^r kB\) in general or
\(n2^k\le 2^r B\) when its columns are distinct. The new charging argument
uses local pattern probabilities of the actual positive set. The coding
branch still uses the full cube of possible decoded words.

## The two charges

For each \(x\in S\) choose an accepting CNF. For each coordinate \(i\) choose
one of that CNF's clauses which is falsified by \(x+e_i\).
Such a clause \(A\) must be satisfied by \(x\) through exactly one literal
of coordinate \(i\). It is free of conflicting literals. Write \(w(x,i)\)
for its width.

If the mean of \(w(x,i)\) is at most \(k\), the satisfiability coding
argument gives \(|S|2^q\le M2^n\). In a random variable order, variable \(i\)
is forced if it is last in its critical clause, with probability \(1/w(x,i)\).
For one fixed order and CNF, different accepted words have disjoint
sets of codes, where the code ignores the bits already forced.
Jensen's inequality applied to the reciprocal width and then to
\(2^{\#\text{forced}}\) gives the stated bound. This is the coding branch
in the verified Desk result. [Paturi, Pudlák and Zane](https://cjtcs.cs.uchicago.edu/articles/1999/11/contents.html)

For the other branch, charge a pair of width \(w\) the integer
\((w+2-k)_+2^k\). The total is at least \(2|S|n2^k\) since the average
width is at least \(k\). Sum the charges clause by clause.
For a fixed width-\(w\) clause and a chosen coordinate in it, the
critical word must realize one prescribed pattern on the support.
There are \(w\) choices and every \(x\) realizes at most one of them.

If \(w\le t\), the charge against that clause is at most
\[
 |S|\frac{w(w+2-k)_+2^k}{2^w}\le 2k|S|.
\]
The scalar bound attains equality at \(w=k\) and follows on
\(w\ge k\) by induction, since
\((w+1)(w+3-k)\le2w(w+2-k)\) for \(w\ge k\ge3\).
The \(w=k-1\) case is immediate and smaller \(w\) pay zero.

For \(w>t\), the elementary bound tests only \(t\) variables of each
pattern. The contribution is at most
\(|S|n(n+2)2^{k-t}\). The arithmetic hypothesis gives the same
\(2k|S|\) upper bound per clause, and summing proves the elementary result.

## Removing the logarithmic margin

For the sharper bound on wide clauses, put
\[
 R(w,t)=\sum_{j=0}^{\lfloor t/2\rfloor}\binom wj .
\]
Under \(t\)-wise uniformity each point pattern on \(w\) positions
has probability at most \(1/R(w,t)\).
For a pattern \(p\), sum all the characters
\((-1)^{\sum_{i\in A}(x_i+p_i)}\) with \(|A|\le\lfloor t/2\rfloor\).
The square has expectation \(R(w,t)\) by orthogonality and equals
\(R(w,t)^2\) on \(p\). This is the standard upper bound on atom size
under limited independence. [Benjamini, Gurel-Gurevich and Peled](https://arxiv.org/abs/1201.3261)

With \(w=t+u\) and \(t\ge4\), split these supports by the number of
positions chosen from the final \(u\), retaining zero, one or two.
Among the first \(t\) positions, there are at least
\(2^{t-1}\), \(2^{t-3}\) and \(2^{t-5}\) choices, respectively.
For each count leave \(0,2\) or \(4\) positions unused and take a subset
of at most half of the remaining positions. The last lower bound is
valid at \(t=4\) also, with \(2^{-1}\) there. Thus
\[
 R(t+u,t)\ge 2^{t-5}D(u),\qquad
 D(u)=16+4u+\binom u2=16+\tfrac72u+\tfrac12u^2.
\]
When the available independence is \(t\ge k+4\), use \(t'=k+4\).
For \(w=t'+u\) we have
\[
 (k+4+u)(u+6)
 \le k\bigl(12+\tfrac72u+\tfrac14u^2\bigr)
 \le kD(u),
\]
using \(k\ge4\). Hence \(w(w+2-k)2^k/R(w,t')\le 2k\).
When the available independence is \(t\ge k\), use \(t'=k\).
Then \(2(k+u)(u+2)\le kD(u)\) using \(k\ge4\) again. This gives
\(w(w+2-k)2^k/R(w,t')\le16k\) and therefore the bottom bound \(8kB\).

## A family where the earlier bottom bound was vacuous

Take even \(m\), \(N=2^m\), \(L=2^{m/2}\) and \(d=\lfloor m/8\rfloor\).
Begin with the binary evaluation matrix whose rows are the square-free
monomials of degree at most \(d\) on \(\mathbb F_2^m\) and whose columns
are the evaluation points. It has
\(\sum_{i=0}^d\binom mi=N^{H_2(1/8)+o(1)}\) independent rows and
\(H_2(1/8)>1/2\). Retain \(r=L+2m\) of the rows in a fixed order,
including the constant and all linear monomials, to obtain \(H\).
Its columns are nonzero and distinct. Its row code has minimum
distance \(D\ge2^{m-d}\ge N^{7/8}\). For the distance calculation,
split a nonzero degree-\(d\) polynomial as \(g(y)+b h(y)\) in the last bit.
If \(h=0\), the nonzero support of \(g\) is counted twice. Otherwise
the weight of \(g\) plus that of \(g+h\) is at least the weight of \(h\),
of degree at most \(d-1\). This yields the minimum distance estimate
by induction. Taking a subset of rows preserves the estimate.

The kernel \(S=\ker H\) has full uniform projections on every support
of size at most \(D-1\). In fact the complementary columns span
the whole syndrome space. Otherwise a nonzero row combination
would annihilate all complementary columns, contradicting the row
code distance. Each prescribed bit pattern on the support therefore
has the same number of completions. Isolation follows from nonzero
columns, and \(|S|=2^{N-r}\).

Use \(q=r+k\), with \(k\) the largest integer such that \(k(r+k)\le N\).
Then \(k=((\sqrt5-1)/2-o(1))\sqrt N\). The dichotomy gives
\[
 M\ge 2^k \quad\text{or}\quad B\ge (N/k)2^k .
\]
Thus every exact depth-three circuit for these explicitly generated
kernels has size at least \(2^{((\sqrt5-1)/2-o(1))\sqrt N}\).
The elementary theorem alone suffices because \(D-1\gg k+\log_2 N\).

For *every* parameter pair \(k,q\) allowed in the earlier
distinct-column dichotomy, either \(q\le L\) or \(k\le L\) since
\(kq\le N\). In the first case \(2^{q-r}\le 2^{-2m}<1\). In the second,
\(N2^{k-r}\le N2^{-2m}<1\). Thus the entire previous dichotomy
is vacuous on this family. The conclusion concerns exact
depth-three circuits with shared bottom clauses.

## Equal low moments with different depth-three size

The large lower bound here is an exact-function lower bound.
For the same lengths \(N\) and ranks \(r=L+2m\), let \(d_0=\log_2 N\).
On \(r\) disjoint blocks of \(d_0+1\) variables, require each block to have
even weight and leave all other bits free. These blocks fit for all large
\(m\). The new truth set \(S'\) has size \(2^{N-r}\), and every marginal
on at most \(d_0\) coordinates is uniform because it fixes a proper subset
of each block. Thus \(S'\) and the Reed–Muller kernel above have
identical AND moments through \(d_0\), namely \(2^{N-r-|A|}\)
on a set \(A\) of coordinates.

The block truth set has an exact CNF with \(r2^{d_0}=O(N^{3/2})\)
distinct clauses, one clause per forbidden pattern in each block.
The other truth set requires \(2^{\Omega(\sqrt N)}\) gates even in the
depth-three model. A depth-three lower bound on a specific truth set can
therefore coexist with a polynomial circuit for its full logarithmic
moment profile. In the charging proof, one-bit isolation distinguishes
the two truth sets.

## An exact count for kernel clauses

For a full-row-rank binary \(H\), fix a support \(J\) of size \(w\).
Write \(U=\operatorname{span}\{H_i:i\notin J\}\),
\(\delta=r-\dim U\), and let \(p\) be the pattern falsifying a clause
on \(J\). A critical pair \((x,i)\) from the kernel has \(i\in J\)
and \(x|_J=p+e_i\). The number is exactly
\[
 |\{i\in J:\overline{H_i}=\overline{H_Jp}\}|
 \;2^{n-w-\dim U}
\]
in the quotient by \(U\). For each displayed position the remaining
linear system is solvable, with \(2^{n-w-\dim U}\) completions.
All quotient classes are attained by some \(p\), so the maximum over
width-\(w\) clauses on \(J\) uses the largest multiplicity of a projected
column. This gives an alternative charge when projection deficiencies
are known beyond the first failure of full uniformity.

## Verification scope

`UniformKernelBudget.lean` checks the finite elementary theorem
`PPZ.uniform_tradeoff`, including the exact split by average clause
width, the pattern count and all constants in the elementary branch.
The coding stage is adapted from the accepted Lean source of
[uwe-schwarz](https://opengoat.com/blob/3bc475516fd11e94dc3a5b39e4bb9e8f8ae1009f0d019df3cc31e9fc7e3d3f6c).
Its theorem \`PPZ.tradeoff_from_pattern_bound\` also checks the
transfer from a support-pattern cap to the depth-three tradeoff.
\`SpectrumCharge.lean\` checks the orthogonal atom argument as a finite
integer sum and both wide-clause arithmetic estimates. The low-degree
basis count, the exact kernel count and the asymptotic application are
proved in the text.
