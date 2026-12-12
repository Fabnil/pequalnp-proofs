# Exact moment repair on products of Hamming slices

Partition the \(n\) coordinates into blocks \(B_b\). Let \(Z\) be
the domain specified by \(|x\cap B_b|=k_b\) for every block.
Write \(N=|Z|\), \(f=\sum_b\min(k_b,|B_b|-k_b)\), and
\(M=\sum_{j\le d}\binom nj\). The features are
\(m_S(x)=\mathbf 1[S\subseteq x]\) for \(|S|\le d\).
Fix constants \(c,C_0>0\), and suppose \(f\ge cn\) and
\(d\le C_0\log_2(n+2)\).

**Theorem.** For sufficiently large \(n\), every integral order-\(d\)
profile with a fractional realization on \(Z\) in
\([\epsilon,1-\epsilon]\), where
\[
\epsilon\ \ge\ \frac{2^{C\log_2^4(n+2)}}{N},
\]
has a Boolean realization on \(Z\) by a circuit of size
\(2^{O(\log^4(n+2))}\). The constant \(C\) can depend on \(c,C_0\).
The hypothesis uses slack relative to \(Z\). The profile may be on
the boundary of the full-cube moment zonotope.

## Bounded integer section

Complement whole blocks when necessary, so \(k_b\le |B_b|/2\).
Changing variables this way preserves the space of order-\(d\)
features and the integrality of their moments, by expanding
products of the factors \(1-x_i\).

An integer vector \(\Delta\) of moments on \(Z\) satisfies
\[
\Delta_S=0\quad (|S\cap B_b|>k_b),\qquad
\sum_{i\in B_b\setminus S}\Delta_{S+i}
     =(k_b-|S\cap B_b|)\Delta_S\quad(|S|<d).
\tag{1}
\]
These conditions suffice for a signed integer realization.
If \(\max_S|\Delta_S|\le B\), there is such a realization with
total absolute weight at most
\[
(B+1)\,2^{O(d^4+(d+1)^2\log(n+2))}.
\tag{2}
\]
The supporting rows can be chosen from a fixed list of
\(2^{O((d+1)\log(n+2))}\) anchors independent of \(\Delta\).

### The integral kernel in one block

For \(j\le |B_b|/2\), on arrays indexed by \(j\)-subsets let
\(D_j\) sum the entries over the supersets of each
\((j-1)\)-subset. A ballot \(j\)-set \(S=\{s_1<\cdots<s_j\}\)
has \(s_i\ge2i\), in the order \(1,\ldots,|B_b|\) of the block.
Choose distinct partners \(t_i<s_i\) outside \(S\), with \(t_i\le2j\).
At step \(i\), \(\{1,\ldots,2i-1\}\) contains at most \(i-1\)
elements of \(S\) and at most \(i-1\) used partners.

Form the signed array \(v_S\) supported on the \(2^j\) transversals
of the pairs \(\{s_i,t_i\}\). Its coefficient is \(+1\) on \(S\)
and changes sign for every replacement by a partner.
A \((j-1)\)-subset leaves at least one pair unrepresented,
so the corresponding marginal cancels. Every term other than \(S\)
has strictly smaller potential
\[
\rho(T)=\sum_{i\in T}\min(i,2j+1).
\]
Its range on \(j\)-subsets is \(O(j^2)\).

The map \(D_j\) has full row rank over \(\mathbb R\). If \(U_t\)
is the upward map on \(t\)-subsets, then
\[
D_{t+1}U_t-U_{t-1}D_t=(|B_b|-2t)I.
\]
The off-diagonal terms count the same one-element exchanges,
and the diagonal coefficients differ by \(|B_b|-2t\).
With counting inner products these maps are adjoints, so
\(\|U_tf\|_2^2=(|B_b|-2t)\|f\|_2^2+\|D_tf\|_2^2\).
Take \(t=j-1\). The kernel has dimension
\(\binom{|B_b|}{j}-\binom{|B_b|}{j-1}\). Reflection at the first
prefix with more chosen than unchosen elements bijects the
nonballot \(j\)-sets with the \((j-1)\)-sets. Thus the \(v_S\)
are a basis by their unitriangular restriction to ballot
coordinates. These arrays are the two-row Specht polytabloids.
[Filmus, Orthogonal basis for functions over a slice of the Boolean hypercube](https://www.ias.edu/sites/default/files/math/csdm/14-15/Filmus2015.pdf#page=4)

On ballot coordinates the basis matrix is \(I+E\), where each
column of \(E\) has at most \(2^j-1\) nonzero entries of magnitude
one. Every edge lowers the potential. Hence \(E^h=0\) for
\(h>j(2j+1)\), and the finite geometric series inverse has
integral entries and \(\ell_1\) operator norm \(2^{O(j^3)}\).
The new bound uses the short potential range from the choice
of partners in the first \(2j\) positions.

### Lifting the kernel to moment profiles

Correct the empty moment by a signed multiple of any slice row.
Continue in increasing total degree \(j\). When lower moments
have been corrected, at a multidegree \((j_b)_b\) with
\(\sum_b j_b=j\) the residual array has zero lower marginal in
every block with \(j_b>0\), by (1). The simultaneous kernel is
the tensor product of the separate kernels. This follows by
choosing, in each factor, a basis for the kernel and a basis
for a complementary space, then expanding the tensor product
in these bases. A block with \(j_b=0\) has a one-dimensional
factor with no constraint.

Use products of the ballot arrays as the basis of this kernel.
The unit triangular block is integral and its nonleading
terms decrease the sum of the block potentials. Their range
is \(O(\sum_b j_b^2)=O(j^2)\). A column has at most \(2^j\)
terms. Thus the same bound \(2^{O(j^3)}\) holds for the inverse
in each multidegree. Multidegrees with \(j_b>k_b\) are identically
zero and require no correction.

Lift each basis array to a signed table on \(Z\). In block \(b\)
take one point from each of its \(j_b\) pairs and add fixed
ballast of size \(k_b-j_b\) outside the pairs, which exists
because \(k_b+j_b\le |B_b|\). Take the product of these choices
and alternate the sign on each swap. This signed table has
zero moments of total degree less than \(j\). Its degree-\(j\)
moment array is the required basis vector in its own
multidegree and zero in the other multidegrees. Indeed any
feature that fails to choose a coordinate from each pair
ignores at least one swap, causing cancellation.
If a feature of degree \(j\) meets every pair, it chooses
one position from every pair and no ballast coordinate.

At total degree \(j\), the residual on all multidegrees has
\(\ell_1\)-norm at most \(\binom nj(B+W)\), where \(W\) is the
total absolute mass of the earlier corrections. Lifting one
basis array uses \(2^j\) rows. The next correction therefore
uses weight at most \(2^{O(j^3)}\binom nj(B+W)\).
Multiplying these factors through \(d\) gives (2).
Across all moment degrees there are at most \(M\) choices of
ballot array labels, each with at most \(2^d\) lifting rows.
Choose every ballast once. These rows, together with the
empty-moment anchor, are the fixed anchor list.

## Disjoint Boolean stencils

Through any anchor \(x\in Z\), pair every occupied coordinate
in each block with a distinct unoccupied coordinate in that
block. Independently swapping the \(f\) pairs gives a cube
inside \(Z\). Partition its swaps into \(r=d+1\) groups of sizes
at least \(g=\lfloor f/r\rfloor\). Choose a nonempty subset of
swaps independently and uniformly in each group, and use one
selector bit to toggle that group's chosen subset. Every such
choice is an injective \(r\)-cube of rows with apex \(x\).
Each input coordinate depends on at most one selector bit.
Every feature of degree at most \(d\) therefore ignores at
least one selector bit, giving
\[
\sum_{s\in\{0,1\}^r}(-1)^{|s|}m(x(s))=0.
\tag{3}
\]
[Checked blind-coordinate cancellation](MomentSwapStencil.lean)

For a nonzero selector \(s\), condition on the choices in
all but one active group. The resulting row is uniform on
at least \(2^g-1\) possibilities. For a set \(B_0\) of
previously reserved rows, a union bound shows that all
off-apex rows can avoid \(B_0\) provided
\[
(2^r-1)|B_0|<2^g-1 .
\]
The apex itself may be forbidden. Equation (3), with either
overall sign, expresses either sign of its column in
\(2^r-1\) signed off-apex columns. Choose each reserve row's
initial bit to be zero for a positive coefficient and one
for a negative coefficient. Flipping the complete stencil
then implements exactly that signed apex column. Independent
phases are allowed because the reserve dictionary stores the
individual bits.

Preallocate disjoint copies for each anchor and both signs,
with multiplicity the bound (2) for \(B=M\).
The bank has \(R=2^{O(d^4+(d+1)^2\log(n+2))}\) rows.
Since \(f\ge cn\) and \(r=O(\log n)\),
\(\log((2^r-1)R)=O(\log^4 n)=o(g)\).
The union bound works at each stage.

## Freezing the bank and rounding

The order-\(d\) real feature space on \(Z\) has rank \(K\le M\).
Let \(\Phi\) be an orthonormal basis under the uniform measure.
The product of the symmetric groups on the blocks preserves
this space and acts transitively on \(Z\). The squared evaluation
norm \(\|\Phi(x)\|_2^2\) is therefore constant on \(Z\).
Its average is \(K\), so the norm is exactly \(K\) at every point.

Freeze the bank to its prescribed Boolean bits and compensate
on its complement. The Gram matrix there, normalized by \(N\),
differs from the identity in norm at most \(KR/N\).
The vector of basis moment changes from freezing has norm at
most \(\sqrt K R/N\). Multiplying by the inverse Gram matrix
and evaluating via \(\Phi\) gives an exact pointwise correction
of magnitude at most \(KR/(N-KR)\).
The assumed slack absorbs this correction.

On the complement, keep an independent subset of the original
moment coordinates and use the lexicographic LP objective from
the [full-cube repair theorem](ParityBankMomentRepair.md).
Because the constraints have zero-one coefficients, the optimum
can be chosen with at most \(K\) tie rows. The sign of its dual
comparison is given by fixed cofactors and the largest relevant
binary index. It takes size polynomial in \(n,M\).
This argument applies to any finite set of rows with succinct
membership in its complement, and the present domain test is
just a count in each block and the bank dictionary.

After rounding the ties, every original moment discrepancy
has magnitude at most \(K\) and is integral. The discrepancy
obeys (1), since both the fractional witness and the rounded
table are supported on \(Z\). The signed section and the
preallocated Boolean stencils remove it exactly.
An explicit dictionary for the reserve and the flipped bits
takes \(O(nR)\) gates. This proves the circuit bound.

## Boundary profiles on the full cube

For \(d\ge2\), the product of slices is the zero set of
\[
P(x)=\sum_b\left(\sum_{i\in B_b} x_i-k_b\right)^2 .
\]
Set the table to one outside \(Z\). Any table matching its
order-\(d\) moments also maximizes the pairing with \(P\)
and therefore has the same forced exterior. The theorem
gives small Boolean realizations of these boundary profiles
when their restricted witness has the stated slack. The
exterior test uses only the known block weights.

For instance, take \(z(x)\) on \(Z\) to be independent unbiased
bits. Put \(\gamma=N^{-1}\sum_x (z(x)-1/2)\Phi(x)\).
Then \(\mathbb E\|\gamma\|_2^2=K/(4N)\).
With probability at least \(1-4K^2/N\), the table
\(y(x)=1/2+\Phi(x)\cdot\gamma\) takes values in \([1/4,3/4]\).
It matches the moments of \(z\) exactly by orthonormality.
Thus for \(d=\lceil\log_2 n\rceil\) almost every such random
residual profile on this explicit full-cube face has a
quasipolynomial-size realization. The theorem requires
relative slack for general prescribed residual profiles.

Lean verifies the cancellation with a missing selector
and the strict decrease for capped tableau indices.
The kernel dimension, integer section, reserve construction
and asymptotic gate bounds are established in the text.

### Unions of weight cells

The only use of linear \(f\) in the proof is to fit the bank
inside its swap groups. For \(d=O(\log n)\), the same estimates
hold with \(f\ge(\log_2(n+2))^6\) for sufficiently large \(n\).
This covers unions of product slices as follows.

Suppose a degree-at-most-\(d\) exposing polynomial depends
only on the weights of disjoint coordinate blocks, with
\(Q=\prod_b(|B_b|+1)=2^{o(n)}\) possible weight cells. Fix
the signs off its zero set and choose the bits on the zero
set independently and uniformly. Take a threshold \(f_0\)
such that \(f_0=o(n)\) and
\(f_0/(\log_2 Q+\log_2^6(n+2))\to\infty\).
Each zero cell with \(f\ge f_0\) has at least \(2^{f_0}\) rows
by its swap chart. The preceding random-witness bound and
a union bound show that with probability
\(1-O(QM^2 2^{-f_0})\) the bank construction applies to
every such cell. Preserve the moments on each cell separately.

For a cell with \(f<f_0\), binomial entropy bounds and concavity
of binary entropy give at most \(2^{n H_2(f_0/n)}\) rows,
regardless of the number of blocks. Hardwiring every such
row across all thin cells costs \(2^{o(n)}\). The indicator of
each cell is a set of block weight tests. The total circuit
size for the rich cells, thin cells and forced exterior
is \(2^{o(n)}\). This applies, for example, at order
\(d=\lceil\log_2 n\rceil\) to zero sets of polynomials
counting fully occupied disjoint blocks of length \(d\).

### Relative interior can have too little slack

Take a single \(k\)-slice with \(\min(k,n-k)\ge d+1\), and
fix a row \(x_0\). Let \(\ell(x)=|x\setminus x_0|\) be its
swap distance from \(x_0\). Put \(z(x)=0\) exactly for
\(\ell(x)\le d+1\) and \(\ell(x)\equiv d\pmod 2\), and put
\(z(x)=1\) elsewhere.

Every row with \(\ell(x)\le d\) lies in a cube of \(d+1\)
disjoint swaps from \(x_0\). The values of \(z\) alternate
with the parity of the swap selectors throughout this cube.
Suppose a restricted polynomial of degree at most \(d\)
is nonnegative on the ones and nonpositive on the zeros.
Its alternating sum on this cube is zero by (3), and all
summands have the same weak sign. It must vanish at that
row. Thus it vanishes on all rows at swap distance at most
\(d\), which determine each restricted polynomial. Indeed
for any row, use a cube of the swaps from \(x_0\) to that row.
The values at selector weight at most \(d\) determine all
coefficients by Boolean Möbius inversion. This rules out a
nonzero weak separator, so the profile is in the relative
interior of the slice moment zonotope.

Choose a \(d\)-set \(T\) disjoint from \(x_0\). Among the
\(\binom{n-d}{k-d}\) rows containing \(T\), exactly
\(\binom{k}{d}\) have \(z=0\). Such a zero must have swap
distance \(d\), hence its entire outside part is \(T\).
Matching the \(T\)-moment with a witness bounded by
\(1-\epsilon\) implies
\[
\epsilon\ \le\
\frac{\binom{k}{d}}{\binom{n-d}{k-d}}.
\]
For \(k=n/2\) and \(d=\lceil\log_2 n\rceil\) this is at most
\(2^{O(\log^2 n)}/N\). Relative interior alone therefore
does not ensure the margin of the theorem. This example
has a small Boolean circuit given just its swap distance.
