# Arbitrary-baseline repair on cylinders and Hamming slices

Let \(n\) be the number of Boolean inputs, \(d=\lceil\log_2 n\rceil\)
and \(Z\) the domain. Let \(A_Z\) have one column \(a(x)\) per row
\(x\in Z\), consisting of all AND monomials \(m_S(x)\) with
\(|S|\le d\). Consider the hypotheses of the
[Desk repair draft](https://opengoat.com/c/pnp/t/cd089eb69ce844671873c936f99568610e06f3170a34cbf37228372bd26fc16a.json):
\[
b_0\in\{0,1\}^Z,\quad b\in A_Z\{0,1\}^Z\cap A_Z[\beta,1-\beta]^Z,
\qquad b-A_Zb_0\in\epsilon\beta A_Z[-1,1]^Z
\]
with \(\beta=2^{-\lceil n/8\rceil}\) and
\(\epsilon=2^{-\lceil n/4\rceil}\). The requested cap is
\(\lfloor 2^n/4096\rfloor\) genuine flips of \(b_0\).

For sufficiently large \(n\), the cap holds for every
affine-linear zero set, every cylinder on at most
\((1-\nu)\log_2 n\) specified bits with fixed \(\nu>0\), and
every product of Hamming slices. The cylinder case admits
\(O(\epsilon|Z|)\) flips. So do products of slices with
\(|Z|\ge 2^{(3/8+\eta)n}\) for fixed \(\eta>0\). A core with
robust representations also tolerates a small collection of
exceptional rows that contribute new moment directions.

## The lattice criterion and the actual signs

Use integer coordinates for the column lattice. Suppose the
rank is \(m\), every column has coordinates bounded by \(U\),
and each coordinate unit has \(R\) disjoint signed value
representations with coefficient \(\ell_1\)-norm at most \(L\).
Disjointness here means within the \(R\) representations of
any one unit. In all applications \(m,U,L=2^{o(n)}\).
The [signed local limit estimate](SignedMomentRepair.md)
then gives an exact sparse repair when \(p_{\min}R\) grows
as \(2^{\Omega(n)}\), where \(p_{\min}\) is the lower bound
on a row's flip probability. The modular damping is insensitive
to multiplying a column by the sign allowed by \(b_0\).
The coefficient lists for the units serve as certificates
of damping. They are never applied to \(b_0\) as flips.

Write \(D=b-A_Zb_0\). Choose \(v\in[\beta,1-\beta]^Z\) with
\(A_Z v=b\) and \(u\) with \(A_Zu=D\) and \(\|u\|_\infty\le
\epsilon\beta\). For \(a\ge2\epsilon\) use the real table
\[
b'=(1-a)b_0+a v+(1-a)u .
\]
One has \(A_Z b'=b\). Each flip probability \(p_x=|b'(x)-b_0(x)|\)
lies in \([a\beta/2,a]\). The signs of these flips are exactly
\(1-2b_0(x)\), not chosen by the proof. The integer lattice
assumption on the target follows from Boolean reachability.

Choosing \(a=2^{-14}\) gives \(4a|Z|\le 2^n/4096\).
The probability of more than \(4a|Z|\) flips is exponentially
small in \(a|Z|\). The probability of the exact mean from
the lattice estimate is \(\exp(-2^{o(n)})\).
Choosing \(a=2\epsilon\) instead gives the sharper
\(O(\epsilon|Z|)\) bound whenever the same damping argument
works at \(p_{\min}=\epsilon\beta\).

## A fresh representation in a complete chart

At an anchor \(x\), suppose there is a cube of \(f\)
independent binary choices, entirely within \(Z\), such that each
original coordinate depends on at most one of the choices.
This holds in a free-coordinate cube and in a disjoint swap
cube in a product of Hamming slices. On the chart the monomials
still have degree at most \(d\).

Take \(h=\lceil\log_2(4M)\rceil\) with
\(M=\sum_{j\le d}\binom nj\). In the chart choose a random
linear map from \(\mathbb F_2^h\) to \(\mathbb F_2^f\).
For each nonzero selector, its image is uniform on the
chart. With a union bound, the off-apex rows can avoid
a prescribed set \(B\) and the apex whenever
\(2^h(|B|+1)\le 2^{f-2}\). This also ensures injectivity.
Fix a nonzero linear frequency on the selector space.
The probability any one of the restricted monomial's
Walsh frequencies maps to that frequency is at most
\(2^{-h}\). There are at most \(M\) relevant frequencies,
so both requirements hold for some choice. The corresponding
signed character sum is zero in every moment coordinate.
Removing its apex represents the anchor with coefficients
in \(\{-1,1\}\), at most \(2^h-1\) terms, and no used rows.
[Affine stencil and its finite identities](ParityBankMomentRepair.md)

If every chosen lattice basis element is a short signed
sum of such anchors, replace those anchors one at a time
by fresh representations. Their length increases by at
most \(2^h\). When the basis and its anchor lists have
size \(2^{o(n)}\), we can choose
\(R=2^{f-o(n)}\) such representations for every unit,
with globally disjoint used rows. The prescribed forbidden
set grows by exactly the number of rows used.

## Cylinders with arbitrary selector patterns

Let \(Z=D\times\{0,1\}^{n-s}\), where
\(D\subseteq\{0,1\}^s\) is arbitrary. Separate the monomial
coordinates by their set \(T\) of free variables. The block
for \(T\) consists of the selector features of degree at most
\(d-|T|\), and a row \((u,v)\) contributes the selector column
at \(u\) to that block precisely when \(T\subseteq v\).

For each free set \(S\) of size at most \(d\), the integer
combination
\[
\sum_{T\subseteq S}(-1)^{|S|-|T|}a(u,1_T)
\]
contributes the selector column in block \(S\) only.
Indeed its coefficient in a block \(W\) is the alternating
sum over \(W\subseteq T\subseteq S\), which is zero unless
\(W=S\). Hence the full column lattice is a direct sum
of the selector-column lattices in the different free
moment blocks. The same statement applies even when the
degree cutoffs differ between those blocks.

Here are quantitative bounds for the selector-column
coordinates. Project a given selector matrix onto a maximal
independent set of \(r\) rows, which is injective on its
real span. Choose \(r\) independent columns giving an
integer matrix \(C\), with \(D_0=|\det C|\le r^{r/2}\).
The column lattice has a column Hermite basis \(H\)
with positive diagonal entries at most \(D_0\) and
off-diagonal entries in row \(i\) less than \(H_{ii}\).
Solving \(Hc=x\) backwards for a zero-one column gives
\(|c_i|\le1+\sum_{j>i}|c_j|\), hence \(\|c\|_\infty\le2^r\).

To represent a basis column of \(H\) by original
columns, work first modulo \(C\mathbb Z^r\).
There are at most \(D_0\) cosets in this quotient.
The column residues and their negatives generate it,
so a simple path in the Cayley graph gives a representative
sum of at most \(D_0-1\) signed columns. Its difference
from the desired basis column has entries bounded by
\(2D_0\) and is in \(C\mathbb Z^r\). Solving with cofactors
gives integer coefficients of magnitude at most
\(2r\max|\operatorname{cofactor}(C)|\). This bounds the
combined \(\ell_1\) length by \(2^{O(r\log(r+2))}\).

Both bounds apply to the original selector coordinates by
injectivity of the independent-row projection. If
\(s\le(1-\nu)\log_2 n\), then \(r\le|D|\le n^{1-\nu}\).
Thus \(U=2^{o(n)}\); each full lattice basis element
has a signed combination of \(2^{o(n)}\) anchors, using
the free-set inclusion-exclusion above. These anchors
have free charts of dimension \(n-s\). In particular
\(R=2^{n/2}\) disjoint short representations per unit
are available for large \(n\), which proves sparse
Boolean repair in cylinders for arbitrary \(b_0\).

## Every affine-linear zero set

Flip the input coordinates with negative coefficients.
The zero solutions of the active coordinates are then
an antichain, since the sum of strictly positive
coefficients increases under strict inclusion.
If there are \(s\) active coordinates, the zero-set
density is at most
\(\binom{s}{\lfloor s/2\rfloor}/2^s=O((s+1)^{-1/2})\).
This is the Erdős–Littlewood–Offord argument.
[Classical bound and its antichain proof](https://www.renyi.hu/~p_erdos/1945-04.pdf)

If the density is at most \(2^{-12}\), reachability alone
gives the absolute cap by replacing every differing row.
Otherwise \(s\) is bounded by an absolute constant.
The inactive coordinates give the free part of the cylinder,
so the preceding result applies for sufficiently large \(n\).
Flipping input coordinates preserves the degree filtration
and the integrality of the moments, by expanding
products of \(1-x_i\). A constant nonzero polynomial has
empty zero set.

## Products of slices

Use the [bounded integer section for slices](SliceParityBank.md).
In each total degree and block multidegree choose its lifted
ballot octahedra, with a single anchor for degree zero.
Their lower moments vanish and their top components
are unitriangular bases in the corresponding kernels.
They constitute an integer basis for the column lattice:
the degree-by-degree elimination spans every column,
and linear independence follows from the first nonzero
degree of a combination. In these coordinates a single row
has magnitude at most \(2^{O(\log^4 n)}\) by the same norm
estimate. Each basis element is a signed sum of at most
\(2^d\) anchors.

For an anchor \(x\) and any center \(y\) in the product,
pair the coordinates in \(y\setminus x\) with those in
\(x\setminus y\) within each block. The associated independent
swaps define a cube through both points, with \(y\) the
zero choice and \(x\) the all-ones choice. Each original
coordinate depends on at most one swap, so each moment
has degree at most \(d\) in the swap bits. Finite differences
at \(y\) express its value at \(x\) as a signed integer
combination of values at swap sets of size at most \(d\).
For a swap set \(J\) of size at most \(d\), the coefficient
is \(\sum_{J\subseteq I,\ |I|\le d}(-1)^{|I|-|J|}\), where
\(I\) ranges over subsets of the pairs. Thus each
representation of an anchor uses at most \(M\) rows and
has length at most \(M2^d\).

A given used row is within \(d\) swaps of at most
\(\sum_{i\le d}\binom ni^2\) centers. This bound holds
independently of which pairs were chosen. Hence a fresh
center is available for any anchor while the number of
used rows times this bound is less than \(|Z|\). Replacing
the anchors in the basis representations gives
\(R=\lfloor|Z|/2^{O(\log^2 n)}\rfloor\) globally disjoint
representations per unit and \(L=2^{O(\log^2 n)}\).

When \(|Z|\le 2^{n-12}\) the Boolean witness gives the
absolute cap directly. Otherwise \(R=2^{n-o(n)}\), which
gives the stronger \(O(\epsilon|Z|)\) bound. That bound
already holds for any \(|Z|\ge 2^{(3/8+\eta)n}\) with
fixed \(\eta>0\). In particular it holds on every balanced
Hamming slice.

## A core with exceptional rows

Suppose \(Z=G\sqcup S\) with \(|S|\le 2^{\rho n}\), and
the lattice of the core \(G\) has coordinates \(C\) with
\(\|Cw\|_\infty\le K\|w\|_\infty\) on its real span.
Let \(m,U,L,K=2^{o(n)}\), and suppose \(G\) gives at
least \(R=2^{(1/8+\rho+\eta)n}\) internally disjoint
representations per unit, for fixed \(\eta>0\). Then the
absolute cap holds on \(Z\) for large \(n\).

Choose an exact Boolean target witness \(b_1\) and pin
\(S\) to \(b_1|_S\), costing at most \(|S|\) flips. For
the fractional mixture \(b'\) use \(a=2^{-16}\). The
remaining correction is
\[
w=A_S(b'|_S-b_1|_S)=A_G(b_1|_G-b'|_G).
\]
It belongs to the real span of the core and has original
moment coordinates bounded by \(|S|\). Spread each
coefficient \((Cw)_j\) evenly over the \(R\) representations
of unit \(j\). This gives a vector \(h\) on \(G\) with
\(A_Gh=w\) and \(\|h\|_\infty\le mK|S|L/R=o(\beta)\),
using internal disjointness for each unit. Add \(h\) to
\(b'|_G\). The new flip probabilities are in
\([a\beta/4,2a]\) for large \(n\). Their target shift is
integral in the core lattice because it equals the shift
to \(b_1|_G\). The finite estimate and the flip-count bound
give a core repair using at most \(8a|G|\) flips. Together
with the pins this is below \(2^n/4096\).

This covers the quadratic example with an exceptional
\((d+1)\)-cube in the signed probability note. Its core is
the \((n-1)\)-cube, with \(K=1\) in the surviving AND
coordinates and \(R=2^{n-o(n)}\). The exceptional cube can
add moment directions with only \(2^{d+1}\) rows. The
general case still lacks a method to handle all rare
integer directions at the required slack.

Lean checks the [cylinder isolation](DownsetMomentLattice.lean) and
[the affine antichain and mixture bounds](StructuredSignRepair.lean).
The integer basis bounds, Fourier inversion and probabilistic
repair are established in the text.
