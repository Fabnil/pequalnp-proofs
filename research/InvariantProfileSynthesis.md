# Exact synthesis of block-symmetric moment profiles

Write \(X=\{0,1\}^n\), \(d\le C_0\log_2(n+2)\), and
let \(A_Z\) have the AND monomials of degree at most
\(d\) as rows and the points of \(Z\subseteq X\) as
columns. Its integer column lattice is \(\Lambda_Z\).

**Theorem.** Partition the input into a fixed number
\(t\) of blocks, the smallest having \(n_{\min}\ge\alpha n\)
for a fixed \(\alpha>0\). For any Boolean-reachable
profile \(\mu\), let \(\bar\mu\) be its average under
all permutations within these blocks and let
\(E=\|\mu-\bar\mu\|_\infty\) in the original AND coordinates.
Then \(\mu\) has a Boolean realization of full-binary
circuit size at most
\[
 (1+E+2^{n-n_{\min}})
       2^{O((\log(n+2))^{\max(2t+5,\,4t+2)})}.
 \tag{A}
\]
In particular, full permutation invariance gives
\(2^{O(\log^7 n)}\) gates. This holds for boundary
profiles and for interior profiles with arbitrary
slack. At order \(\lceil\log_2n\rceil\) the bound
meets the [Desk size cap](https://opengoat.com/c/pnp/t/9df9d6d823288ee0355f4660c8731c175edb80152cf69febd72ad115d29da883.json)
for all block-invariant profiles at sufficiently large
\(n\). The theorem also meets the cap when
\(E\le 2^{(1-\eta)n}\) for fixed \(\eta>0\).
All these circuit bounds are nonuniform.

A first rounding may land in the wrong coset of
the columns available for repair. A short subsequence
of genuine Boolean changes fixes that coset before
exact local repair. The count of these changes
depends on the quotient exponent and logarithmic
order, allowing a quotient of very large order.

## Lattice coordinates on a union of product slices

A slice of a block of size \(m\) consists of its
\(k\)-subsets. Call \(A=\{a_1<\cdots<a_i\}\) ballot if
\(a_j\ge2j\) for every \(j\), using positions \(1,\ldots,m\).
When \(d\le k,m-k\), the map from signed integer
combinations of \(k\)-subsets to the ballot moments
\(\mathbf 1[A\subseteq x]\), \(|A|\le d\), has an
integer section on all integer targets, with bounded
weight. To see this, use the lifted ballot octahedra
of the [slice construction](SliceParityBank.md).
A level-\(i\) lift has zero moments below \(i\).
On ballot \(i\)-sets it has coefficient one on the
diagonal, and all other coefficients lower the potential
\(\sum_{a\in A}\min(a,2i+1)\). The range is \(O(i^2)\)
and the column weight is at most \(2^i\), so the
triangular inverse has norm at most \(2^{O(i^3)}\).
Correct levels \(0,\ldots,d\) in order. With at most
\(\binom mi\) coordinates at each level, this gives a
section of weight at most
\((B+1)2^{O(d^4+(d+1)^2\log(n+2))}\) for targets bounded
by \(B\). The real section is linear and obeys the
same bound with \(B\) in place of \(B+1\). All such
sections use a fixed list of anchors for that slice.

For moment rows of degree \(j\) in the block, change
coordinates to
\[
 b_{j,A}=\sum_{\substack{|S|=j\\S\supseteq A}}b_S
 \qquad (A\text{ ballot},\ |A|\le j).
\]
This is square with an integral inverse. Its matrix
is the ballot evaluation map on the \(j\)-slice through
order \(j\), which is integrally onto by the section.
The number of ballot sets up to \(j\) is
\(\binom mj\) by reflection. This is an instance of
the ballot coordinates for inclusion matrices.
[Wilson's diagonal form and Bier bases](https://arxiv.org/abs/0709.3144)

For multiple blocks take this tensor row change on
each multidegree \(\mathbf j\) of total at most \(d\).
For a tuple of ballot sets \(\mathbf A=(A_b)_b\), put
\(\mathbf i=(|A_b|)_b\). On the product slice of weights
\(\mathbf k\), the transformed column is
\[
 \left(\prod_b\binom{k_b-i_b}{j_b-i_b}\right)
 \mathbf 1[A_b\subseteq x_b\text{ for all }b].
 \tag{1}
\]
Indeed the sum in each block counts intermediate
\(S_b\) between \(A_b\) and \(x_b\).
[Lean counts the supersets on a slice](MomentSliceCoordinates.lean).
For central slices
with \(d\le k_b,n_b-k_b\), products of the single-block
units give a bounded integral section to all
ballot-tuple coordinates. It follows that on a union
of central product slices indexed by \(K\) the full
column lattice is a direct sum over ballot tuples of
\[
 L_{\mathbf i}(K)=\operatorname{span}_{\mathbb Z}
 \left\{\left(\prod_b\binom{k_b-i_b}{j_b-i_b}\right)_{
                       \mathbf j\ge\mathbf i,\ |\mathbf j|\le d}
             :\mathbf k\in K\right\}. \tag{2}
\]
Each column lies in the sum by (1), and a lifted
ballot unit on a single slice generates exactly its
displayed vector in its own summand. Only the size
tuple \(\mathbf i\) determines that summand's lattice.

Choose independent columns and a nonsingular square
row minor \(C_{\mathbf i}\) in each summand. The
projection onto those rows is injective on the real
span. Its dimension is at most \(\binom{d+t}{t}\)
and entries are at most \(n^d\). Cramer's rule gives
a bounded real section. For an integer target in the
lattice, first express its residue modulo
\(C_{\mathbf i}\mathbb Z^{\operatorname{rank}}\)
using at most \(|\det C_{\mathbf i}|-1\) signed
columns. Use a simple path in the finite Cayley graph
of the subgroup these columns generate. Cramer's
rule then gives bounded integer coefficients for the
remaining combination of the chosen columns.
Summing over ballot tuples and lifting the units
gives a real or integral section of the raw moments
using a fixed anchor list, with weight at most
\(U(B+1)\) for target magnitude \(B\). The real bound
is \(UB\). Here and below \(U\) can be increased
within \(2^{O((\log(n+2))^{2t+2})}\).
This bound includes the row-change factors, the
sections on a slice and the small-matrix determinants.

If such a union \(G\subseteq Z\) has the same real
moment span as \(Z\), the quotient \(\Lambda_Z/\Lambda_G\)
is finite and is killed by \(Q=\prod_{\mathbf i}|\det C_{\mathbf i}|\),
with rank-zero factors one. The adjugate of the chosen
minor sends this multiple of any integral projected
target into the chosen lattice. Lift by the injective
projection. The product has just one factor per size
tuple, giving \(\log Q=O((\log(n+2))^{2t+2})\).

## Exact rounding through a finite-index set of slices

Suppose \(Z\) and \(G\subseteq Z\) are unions of
product slices and have the same real moment span.
In each slice of \(G\), require that each block has at least
\(f=\lceil(\log_2(n+2))^{2t+4}\rceil\) occupied and
unoccupied positions. Given a reachable target on \(Z\),
suppose there is a fractional representative with
slack at least \(U^{10}/|\Omega|\) on each slice \(\Omega\)
of \(G\). We show that the target has a Boolean realization
on \(Z\) by a circuit of size \(2^{O((\log n)^{2t+2})}\).
All required slice membership tests have polynomial size.

The group \(\Lambda_Z/\Lambda_G\) has exponent at most
\(Q\) and order at most \(Q^M\), where \(M\) is the
number of original moments. The generator count is at most
\(M\) because \(\Lambda_Z\) is a rank-at-most-\(M\) lattice.
The bound on the Davenport constant
\[
 D(H)\le \exp(H)\bigl(1+\log(|H|/\exp(H))\bigr)
\]
gives \(D(\Lambda_Z/\Lambda_G)\le U\) after increasing
\(U\). Here \(D(\{0\})=1\).
[Van Emde Boas–Kruyswijk bound](https://www.cambridge.org/core/journals/proceedings-of-the-edinburgh-mathematical-society/article/product-of-polynomial-values-being-large-power/B9C0A76138A688E3842DC6DA9564BB9B)

For each anchor in the integer section of \(\Lambda_G\),
preallocate actual flip sites to realize \(4U^2\)
copies of either sign of its column. Use the
[swap stencils](SliceParityBank.md) within the anchor's
slice. Pair occupied and unoccupied coordinates in
each block and divide the pairs into \(d+1\) groups.
A toggle per group changes a nonempty subset of
its swaps. Every order-\(d\) monomial ignores some
group, so the alternating sum vanishes. Either sign
of the apex column is represented by off-apex
sites with coefficients \(+1,-1\).
Each group has at least \(\lfloor f/(d+1)\rfloor\)
pairs. The union bound for avoiding reserved sites
gives disjoint stencils, since the total reserve
has size at most \(U^6\) and this group size
dominates \(\log U\). Choose initial Boolean labels
on the reserve to realize the prescribed signs.
Here \(U\) also bounds \(M\), the anchor count and
the length of a stencil.

To freeze these labels in the fractional witness,
compensate separately within each affected slice.
Let \(\Phi\) be an orthonormal basis of its degree-\(d\)
features for the uniform measure and \(B_\Omega=|\Omega|\).
Transitivity gives \(\|\Phi(x)\|_2^2\le M\) everywhere
on the slice. For its reserved subset \(R\), the matrix
\(G_R=B_\Omega^{-1}\sum_{y\notin R}\Phi(y)\Phi(y)^{\mathsf T}\)
has \(\|I-G_R\|\le M|R|/B_\Omega<1/2\).
The real table
\[
 y\longmapsto B_\Omega^{-1}\Phi(y)^{\mathsf T}G_R^{-1}\Phi(x)
 \qquad(y\notin R)
\]
reproduces the moments of the unit column at \(x\).
It has sup norm at most \(2M/B_\Omega\).
The same formula with no reserve spreads a signed
section at this cost per unit of weight.
Freezing costs at most \(2M U^6/B_\Omega\) pointwise,
which the local slack absorbs.

Apply the [lexicographic LP compiler](ParityBankMomentRepair.md)
with the reserve fixed, keeping independent
physical AND coordinates. Round the at most \(M\)
tied rows of the fractional optimum. The resulting
Boolean table has error at most \(M\) in each raw
moment. Its circuit uses fixed cofactors and index
comparisons, and is polynomial in \(n,M\), the
reserve size and the membership cost.

Fix a Boolean realization of the target. The
differences between it and the rounded table give
actual legal flips. Those in \(G\) contribute zero
in the finite quotient. The other flips represent
the desired residue. Remove nonempty zero-sum
subsequences until fewer than \(D(\Lambda_Z/\Lambda_G)\)
remain. Their sum still gives the residue, their
signs are still legal, and they avoid the reserve.
Apply them. The remaining error lies in \(\Lambda_G\)
and is bounded by \(M+U\) in every raw moment.
Its integer section uses at most \(4U^2\) signed
anchor columns, implemented by the reserve.
Each hardwired correction site costs \(O(n)\)
gates. [Lean on the subsequence step](QuotientRepairExtraction.lean)

## Finding an equal-rank gap without a slack hypothesis

Fix a Boolean realization \(z\) of \(\mu\).
Averaging its labels over the block permutations
gives a table \(y\) constant at the density of \(z\)
on each product slice. Its profile is \(\bar\mu\).
Write \(h_{\mathbf k}\) for the smaller of the
numbers of zero and one labels of \(z\) on that
slice.

Call a slice central if each block has at least
\(f\) occupied and unoccupied positions. The union
of all other slices has at most
\[
 E_0=2t(n+1)^f\,2^{n-n_{\min}}
\]
rows. In an extreme block at most \(f-1\) bits
take its minority value, with the other blocks
unrestricted. For a single block \(E_0\) is
quasipolynomial.

For threshold \(a\), take the union of central
slices with \(h_{\mathbf k}\ge a\). The ranks in
(2) can only decrease as \(a\) grows. The sum of
their maximum ranks over size tuples \(\mathbf i\)
is at most the number of pairs
\((\mathbf i,\mathbf j)\) with \(\mathbf i\le\mathbf j\)
and \(|\mathbf j|\le d\), namely \(H=\binom{d+2t}{2t}\).
Take \(H+2\) thresholds \(a_i=U^{12(i+1)}(1+E+E_0)\).
For some adjacent pair \(a,b=U^{12}a\), no rank
decreases in any summand. Let \(Z\) be the union
at \(a\) and \(G\) the union at \(b\).
Nesting and equal ranks give equal real spans.
[Lean checks the equal-rank gap](MomentSliceCoordinates.lean).
If \(G\) is empty then \(Z\) is empty by the
constant moment, and the hardwired part is the
whole circuit.

Keep the true labels of \(z\) off \(Z\).
Hardwire every row of the extreme slices.
On each other removed slice, use the majority
label plus a dictionary of fewer than \(a\)
exceptional rows. There are at most \((n+1)^t\)
slices. The target on \(Z\) is reachable but
differs from the profile of \(y|_Z\) by a vector
of magnitude at most
\[
 E+E_0+2(n+1)^t a .
\]
The first term accounts for \(\mu-\bar\mu\).
Changing a removed layer mean to its true labels
has absolute mass at most \(2h_{\mathbf k}\).
The correction belongs to the real span of
\(\Lambda_Z\) and therefore to that of \(\Lambda_G\).
Its real section followed by reproduction on
each slice gives pointwise cost at most
\(2MU(E+E_0+2(n+1)^t a)/|\Omega|\)
on a slice \(\Omega\) of \(G\).
Its original minority count is at least \(b\),
leaving slack at least \(U^{10}/|\Omega|\) after
the correction. Apply the rounding claim on \(Z\)
and combine it with the hardwired labels.

The largest threshold is at most
\((1+E+E_0)2^{O((\log n)^{4t+2})}\).
Counting the hardwired part, slice tests and exact
rounding proves (A). The whole argument concerns
existence of a circuit and can use an arbitrary
Boolean witness for the profile.
