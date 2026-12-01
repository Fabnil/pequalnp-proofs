# Near-cubic gate lower bounds from affine restrictions

Exact binary inner product on \(2n\) inputs requires \(\Omega(n^3/\log^3(n+1))\) gates in depth four with a bottom XOR layer and at most three AND/OR layers above it. Gates have unbounded fan-in, negated literals are allowed, and bottom parities and clauses can be shared arbitrarily. The bound is nonuniform and counts gates. It also applies to every bent target on \(2n\) bits.

For an exact depth-three AND/OR separator of two affine cosets on \(m\) bits, let \(\lambda\) be the fewest raw coordinates whose XOR separates the cosets on their union. When \(\lambda\ge m^\gamma\) for a fixed \(\gamma>0\) and the total gate count is polynomial, the layered alternating presentation needs \(\Omega(\lambda^3/\log^3(m+1))\) bottom clauses. Conversion from an arbitrary depth-three presentation costs a constant factor and \(O(m)\) unary padding. In particular the ordinary gate lower bound is \(\Omega(m^3/\log^3(m+1))\) when \(\lambda=\Omega(m)\).

## Signed discrepancy after affine restrictions

Let \(V\) be a nonempty affine space over \(\mathbb F_2\) with its uniform measure. Fix allowable affine probes on \(V\) and a target sign \(h:V\to\{-1,1\}\). Assume that for every cell \(E\) defined by equalities of these probes, including \(V\) itself,
\[
  |\mathbb E_V(h\,1_E)|\le 2^{-D}. \tag{1}
\]
These cells are closed under intersection. In a layered OR–AND–OR circuit on the probes, a bottom clause fails on such a cell. Let \(s\) be the number of bottom clause gates and \(t\) the number of AND children of the output. Children can share clauses. Repeated wires into any one AND can be deleted. Dualizing handles an AND output and complements \(h\).

A current restriction \(A\) is a nonempty intersection of clause failure cells. If its codimension in \(V\) is \(u\), its uniform measure in \(V\) is \(2^{-u}\). Applying (1) to \(A\cap E\) gives
\[
 |\mathbb E_A(h\,1_E)|\le 2^{-D+u}. \tag{2}
\]
Both signs have density at least \(1/4\) in \(A\) when \(u\le D/4\) and \(D\) is sufficiently large.

In a CNF with \(b\ge1\) clauses let \(K\) count the failures. Each moment of \(K/b\) is an average of intersections of failures. A polynomial of degree \(d\) in \(K/b\) approximating \([K=0]\) on the grid to error \(\varepsilon\) with coefficient sum \(\exp(O(d))\) therefore bounds the CNF indicator \(G\) by
\[
 |\mathbb E_A(hG)|\le\varepsilon+2^{-D+u}\exp(O(d)).
\]
The small-error approximate degree of NOR gives \(d=O(\min\{b,\sqrt{b\log(1/\varepsilon)}\})\), and grid interpolation gives the coefficient sum bound. In detail, the points \(\lfloor jb/d\rfloor/b\) for \(0\le j\le d\) have gaps at least \(1/(2d)\) when \(1\le d\le b\). The \(j\)-th Lagrange basis polynomial has numerator coefficient sum at most \(2^d\) and denominator magnitude at least \(j!(d-j)!/(2d)^d\). Summing and using \(d!\ge(d/e)^d\) gives a bound \(2(8e)^d\), since the prescribed values have magnitude at most two. The constant case is immediate. For nonzero signed correlation of magnitude \(\beta\), take \(\varepsilon=\beta/2\) to obtain
\[
 D-u\le O\!\left(\sqrt{b\log(2/\beta)}+\log(2/\beta)\right). \tag{3}
\]
A constant child also satisfies (2) directly. Lean checks the moment averaging and the transfer from polynomial approximation to correlation. [de Wolf, Theorem 1](https://arxiv.org/abs/0802.1816) · [Finite moment transfer](AffineCellMoments.lean)

## Low-rank demand after every restriction

A clause is active on \(A\) if its failure intersects \(A\) in a nonempty proper cell. Its rank is the relative codimension of that intersection. Call it low if active with rank at most \(r=\lceil\log_2(64st)\rceil\). A child is live if no clause is identically false. Identically true clauses can be ignored. A nonconstant target requires \(s,t\ge1\).

If the circuit is exact and \(u\le D/4\), some live child has density at least \(1/(4t)\) by balance and exactness. Its signed correlation has that magnitude by one-sidedness. Temporarily drop its active clauses of rank greater than \(r\). This changes the child on a set of measure at most \(s2^{-r}\le1/(64t)\), allowing for wrong-sign acceptance. The remaining CNF of active low clauses has signed correlation of magnitude at least \(1/(8t)\). By (3), if \(D\ge C\log(16t)\) for a sufficiently large constant \(C\), some live child uses at least
\[
 L=\left\lfloor cD^2/\log(16t)\right\rfloor \tag{4}
\]
distinct active low clauses, with a sufficiently small absolute constant \(c>0\).

Under a further restriction the rank of a clause with nonempty failure cell cannot increase, since it is the rank of the same affine equations on a smaller direction space. A constant clause stays constant. Thus a low clause stays low until it becomes constant, and each clause identity enters the low set at most once.

## Selection with an adaptive queue

Set \(p=\ln(4t)/L\), so \(0<p<1\) under the size hypothesis with \(D\) sufficiently large relative to \(\log(16t)\). Queue every first entry into the active low set, including all initially low clauses. Process the queue one clause at a time. Skip a now constant clause. For an active clause either keep the restriction unchanged, or restrict to the clause's failure cell. The latter is a nonempty affine restriction of relative codimension at most \(r\), and kills every live child using the clause. Queue every newly low clause after it. At most \(s\) identities can enter.

For a live child \(j\), let \(a_j\) count its member clauses that were active when processed. A surviving child could only have accumulated such counts on choices that left the restriction unchanged. Let \(i\) count all processed identities, \(H\) count restrictions taken, and put \(\alpha=t/(ps)\). Maintain the potential
\[
 \Phi=\sum_{\text{live }j}(1-p)^{-a_j}+\alpha\big(H+p(s-i)\big).
\]
Initially \(\Phi\le2t\). A skipped constant decreases the budget term and leaves the first term fixed. For an active clause, assign weights \(p\) to taking its failure restriction and \(1-p\) to leaving the restriction unchanged. Each branch that uses the clause is killed by the first choice, and its weight is multiplied by \(1/(1-p)\) by the second choice. Its weighted average is its old weight. A branch that does not use that clause can only lose weight. The budget term has unchanged weighted average since \(i\) increases by one and \(H\) increases with weight \(p\). Thus one of the two choices has potential at most the old potential. Use it. This selection does not require computing the potential efficiently.

Lean verifies the potential step for a finite set of branches with arbitrary nonnegative weights and additional losses allowed on the failure restriction. [Finite potential inequality](AffineClauseSelection.lean)

At exhaustion, \(H\le2ps\). Every final active low clause was processed while active, because a constant clause could not become active again. A final live child with at least \(L\) such clauses would have \(a_j\ge L\), hence would alone contribute \((1-p)^{-L}\ge \exp(pL)=4t\), exceeding the potential bound. But the codimension of the final restriction is at most \(rH\le2rps\). If this is at most \(D/4\), (4) still demands such a child, a contradiction. The rank budget is used only at the final restriction. The queue and potential are defined on all nonempty intermediate restrictions.

We obtain
\[
 s=\Omega\!\left(\frac{D^3}{\log(64st)\log^2(16t)}\right). \tag{5}
\]
In particular, for \(D\ge m^\gamma\) and \(s,t\le m^a\), with \(\gamma,a>0\) fixed and \(m\) sufficiently large, this is \(\Omega(D^3/\log^3(m+1))\) bottom clause gates. The proof counts identities, so arbitrarily many children may share a bottom clause without increasing \(s\).

The polynomial-size consequence also holds under uniform error at most \(2^{-\kappa D}\), for any fixed \(\kappa>0\). Use the final codimension cap \(\min(1/4,\kappa/2)D\). On such a restriction the error is at most \(2^{-\kappa D+u}\), which is below \(1/(100t)\) in the stated regime. The circuit then accepts a constant fraction of the slice and a densest child has false-positive mass at most the slice error, because its accepting set is included in the top output. Subtract twice this error from the child's acceptance density when bounding its signed correlation. Dropping the high-rank clauses still leaves correlation magnitude at least \(1/(8t)\). The rest of the selection and counting proof is unchanged.

## Applications

On \(2n\) bits the uniform Walsh coefficient of the sign of \(IP_n(x,y)=x\cdot y\bmod 2\) at \((a,b)\) is \(2^{-n}(-1)^{a\cdot b}\), by summing over \(y\) first. Every nonempty affine-cell indicator has absolute Walsh coefficient sum one. Thus (1) holds with \(D=n\) for all affine probes and every bent target on this input size. Normalize the three AND/OR layers by pushing negations down, absorbing consecutive gates of the same kind, and padding direct literals with shared unary gates. There are only three positions, so duplication to place gates at a fixed layer costs a constant factor. Both polarities of a bottom XOR are affine probes. With \(S\) gates before normalization, the result has \(O(S+n)\) gates. If \(S\ge n^3\), the theorem follows directly. Otherwise \(s,t\le n^4\) for large \(n\), and (5) gives \(S=\Omega(n^3/\log^3(n+1))\). This measure does not charge wires and places no restriction on the number of inputs of a clause or on the dependence among a child's parity probes.

For two affine cosets, use raw coordinate probes and let \(h\) be the balanced sign of their separating character. For any assignment cell, the signed sum is zero if its tests fail to span that character on the direction of \(V\). If its tests span the character, their rank is at least \(\lambda\), because a basis of the tested forms expresses the character using at most that many coordinates. Hence the cell has density at most \(2^{-\lambda}\), and (1) holds with \(D=\lambda\). Good binary LDPC codes of linear dimension on \(m\) bits have some character with \(\lambda=\Omega(m)\), by counting dual cosets versus low-weight representatives. This choice is existential. The Reed–Solomon–Fano family supplies an explicit example with \(\lambda=\Omega(m/\log m)\). [Coset and LDPC estimates](coset-depth-three.md) · [Explicit family](systematic-coset-independence.md)

For the width-three verifier of inner product with \(2n\) pins, \(2n\) witness bits and \(19n-8\) literal occurrences, a fixed cut address reads the top witness bit. A fixed flag of a sparse cover is a wire reading the same bit. Both projections preserve the bottom-XOR model. Thus the bound applies to the two representations on the same linear-size family, which also admits ordinary fan-in-two circuits of linear size. [Verifier, address and decoding](coset-depth-three.md)

## Closest results and remaining gap

Cheraghchi, Grigorescu, Juba, Wimmer and Xie obtain \(\Omega(n^2/\log^6 n)\) gates at depth four using one-sided branches, restrictions and moment comparisons. Their arbitrary-depth proof also uses affine restrictions that remove gates. The present argument requires a large number of low-rank clauses in some child after each sufficiently small restriction. The potential permits new clauses to enter this class while counting each shared gate only once. Riazanov and coauthors prove an exponential bound when every branch reads its own invertible affine basis. Here the parity probes in a branch may be arbitrarily redundant. The one-sided CNF question remains open for polynomially many arbitrary affine probes and clauses. In the inner-product case an inverse-polynomial-density such branch can be amplified to an exact polynomial-size depth-four circuit. [Cheraghchi et al., Theorem 1.3 and §3](https://eccc.weizmann.ac.il/report/2015/030/download/) · [Riazanov et al., Theorem 19 and §4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.112/LIPIcs.ITCS.2026.112.html) · [Amplification and limitation of the moment premise](coset-depth-three.md)

## One additional bounded layer

Consider exact circuits of form OR–AND–OR–AND–XOR with OR output where each lower OR reads at most \(w\ge1\) affine cells. These cells are conjunctions of affine literals of arbitrary width. Treat each lower OR as a clause. Its failure is a product of at most \(w\) complements of affine-cell indicators. Hence an intersection of \(j\) failures expands with absolute coefficient sum at most \(2^{wj}\) over affine cells. The polynomial bound then uses \(\exp(O((w+1)d))\), so a dense child needs \(L=\Omega(D^2/((w+1)^2\log(16t)))\) active clauses when \(D\) is sufficiently large compared with \((w+1)\log(16t)\).

Any nonconstant clause can be forced false at affine codimension at most \(w\) in the current restriction. Take a point where it is false. From each disjunct choose one affine equation violated there, then fix its probe to the value at that point. The resulting restriction is nonempty and kills the clause. Constants persist, so queue all initially nonconstant clauses. The same potential gives \(H\le 2s\ln(4t)/L\), with codimension cost at most \(w\) per choice. This gives \(s=\Omega(D^3/(w(w+1)^2\log^2(16t)))\) for the layered form. In particular fixed \(w\) yields \(\Omega(n^3/\log^2(n+1))\) for inner product in this model. For growing \(w\), both the coefficient loss and the cost of forcing a clause to fail grow in this proof.
