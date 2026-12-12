# A constant-fraction obstruction to relative Boolean moment repair

For unbounded input sizes \(n\), put \(N=2^n\), \(d=\lceil\log_2 n\rceil\),
\(\beta=2^{-\lceil n/8\rceil}\), and \(\epsilon=2^{-\lceil n/4\rceil}\).
There is a Boolean zero set \(Z\) of a nonzero rational multilinear
polynomial of degree at most \(d\), a parity baseline \(b_0\), and
\[
 b\in A_Z\{0,1\}^Z\cap A_Z[\beta,1-\beta]^Z,\qquad
 b-A_Zb_0\in\epsilon\beta A_Z[-1,1]^Z,
\]
such that every Boolean realization of \(b\) differs from \(b_0\)
on at least \(N/256\) inputs. The construction has \(|Z|\ge N/8\).
Here \(A_Z\) has every AND moment of degree at most \(d\).
On a full Boolean cube, the AND monomials and Walsh characters
of degree at most any fixed order span the same space, by
\(\chi_{\{i\}}=1-2x_i\) and \(x_i=(1-\chi_{\{i\}})/2\).
This also holds after restricting the evaluation domain.
This refutes the \(N/4096\) cap of the
[Desk draft](https://opengoat.com/c/pnp/t/cd089eb69ce844671873c936f99568610e06f3170a34cbf37228372bd26fc16a.json).
A Walsh coefficient on a dense part of the domain inherits the
integer step size from a separate chain, even if the integer
kernel has other directions.

## The chain and its guarded endpoint

The [finite list](guarded-labels.json) contains 129 distinct five-sets
on 12 bits. Each consecutive union contains precisely its two
endpoints among the listed sets. The final set \(F_*=\{0,\ldots,4\}\)
has a disjoint reserve \(T_*=\{5,\ldots,9\}\), and the only listed set
in \(F_*\cup T_*\) is \(F_*\). Bit \(i\) encodes membership of \(i\).

Use \(L\) independent 12-bit blocks and the reflected product
traversal of the lists from the [isolated chain](RareMomentLowerBound.md).
Each step changes one block by a local neighbor and its union
contains only the two endpoints. Since 129 is odd, the final
product label is \(F_*\) in every block. Use a suffix of length
\(K\) of this path and write its labels \(P_0,\ldots,P_{K-1}\).

Use four carrier bits. Keep only the monomials \(x^{P_i}\)
times one carrier bit. Order the four carriers forward in even
cells and backward in odd cells. At exactly label \(P_i\), the
ordered carrier strings \(1100,1010,0111\) force weights
\((a_i,-a_i,-a_i,2a_i)\). At the union of consecutive labels the
common output and next input carrier forces \(a_{i+1}=-2a_i\).
Let \(G_0\) have \(a_i=(-2)^i\) and degree \(k=5L+1\).
Each carrier form has magnitude at most three, so
\(\|G_0\|_\infty<3\cdot2^K\). At the first label and its input
carrier, \(G_0=1\). At the final label and its output carrier
the value is \(c=(-1)^{K-1}2^K\). It stays \(c\) while all
reserved bits vary and all non-label, non-reserve block bits
stay zero, since no other product label can be active.

The polynomials of degree at most \(k\) vanishing on the zero
set of \(G_0\) are exactly its multiples. The zero set contains
all points of weight less than \(k\), every weight-\(k\) point
whose monomial was omitted, and all calibration rows above.
Subset inversion removes the unwanted coefficients, then the
calibration rows leave precisely the first amplitude as a
free parameter.

## Coupling to the dense part

Add five fresh marker bits and multiply \(G_0\) by their
product to obtain \(G\) of degree \(s=k+5\). Add eleven
filler bits ignored by \(G\). The non-tag input \(x\) now has
\(12L+20\) bits. Write \(W_G=\{G=0\}\). The degree-\(s\)
polynomials vanishing there are exactly \(\mathbb R G\).
They are divisible by the marker product. In the quotient,
each nonconstant filler coefficient vanishes on the zero
set of \(G_0\) at degree below \(k\), so is zero. The
constant coefficient is a multiple of \(G_0\).

Let \(S\) comprise the final label, its output carrier and
five fillers. Let \(T\) comprise all reserve bits and the
other six fillers. These disjoint sets have size \(s\) and
exclude every marker. Put \(D=S\cup T\), and write
\(\chi_U(x)=(-1)^{\sum_{i\in U}x_i}\). Fix \(S\) and the
markers to ones and all other bits outside \(D\) to zero.
Allow \(T\) to vary subject to \(\chi_D=-1\). On this
calibration set \(G=c\) by the guarded endpoint.

A polynomial which vanishes on one parity half on bits
\(E\) has Walsh coefficients paired under
\(U\mapsto U\mathbin{\triangle}E\), with a fixed sign.
This follows by multiplying by \(\chi_E\) on the full cube.
If the polynomial is nonzero, its degree is at least
\(\lceil|E|/2\rceil\). At degree at most \(|E|/2\) with
\(|E|\) even, all its nonzero frequencies are subsets of
\(E\) of size \(|E|/2\), since the paired sizes sum to
\(|E|+2|U\setminus E|\).

Write \(\eta=(-1)^s\). If \(f\) of degree at most \(s\)
vanishes where \(\chi_D=1\), its mean on the calibration
set is \(2\eta\widehat f(S)\). A frequency averages to zero
unless its intersection with \(T\) is empty or all of \(T\).
For a proper nonempty intersection, flip one bit inside it
and one outside it to reverse the sign and preserve parity.
Only \(S,T\) remain. Their values there are \(\eta,-\eta\)
and their coefficients are opposite. In particular
\(F=\eta(\chi_S-\chi_T)/2\) is one on the calibration set
and has \(|F|=1\) on the full odd parity half.

Every polynomial of degree at most \(s-1\) vanishing on
\(W_G\cap\{\chi_D=1\}\) is zero. To see this, fix a marker
assignment other than all ones. The whole non-marker cube
is in \(W_G\) and the parity degree bound forces the
restriction to vanish. Factor the product of the five
markers, leaving \(H'\) of degree at most \(5L\). Set the
markers to one and fix any block on fewer than five ones.
This kills \(G_0\). The remaining parity uses
\(2s-10=10L+2\) bits, so \(H'\) vanishes everywhere on
that restriction. Subset inversion in each block forces
every remaining monomial to use at least five bits from
each block. Thus \(H'\) ignores the carrier and filler bits.
Fixing all carriers to zero also kills \(G_0\). The remaining
parity uses \(2s-1\) bits, so this restriction of \(H'\)
is zero. Since \(H'\) ignores the carrier bits, it is zero.

Use two tag bits \(u,v\) and let
\[
 Q(x,u,v)=-c u F(x)+vG(x),\qquad W=\{Q=0\}.
\]
Suppose \(R\) of degree at most \(s+1\) vanishes on \(W\).
Tag \(00\) forces \(R=u f+v g+uvH\), with
\(\deg f,\deg g\le s\) and \(\deg H\le s-1\).
Tag \(10\) forces \(f=0\) on the even parity half.
Tag \(01\) gives \(g=\lambda G\). At tag \(11\), the
common zeros force \(H=0\). At the calibrated zeros of
tag \(11\), \(f=-\lambda c\). Taking the mean gives
\[
 \widehat f(S)=-\lambda c\eta/2 .\tag{1}
\]
If \(R\) is integer-valued, evaluating at a point of tag
\(01\) with \(G=1\) gives \(\lambda\in\mathbb Z\).
Moreover \(W\) has no nonzero annihilator of degree at most
\(s\). At that degree \(f,g\) have degree at most \(s-1\),
so both are zero and then \(H=0\).

## A zero set of the required degree

On each of the four fixed tag slices the rows of \(W\)
span the evaluations of all degree-\((s-1)\) features in
\(x\). At tags \(00,10,01\) this follows respectively
from the full cube, the parity degree bound and the
one-dimensional annihilator at degree \(s\) of \(W_G\).
At tag \(11\) it follows from the common-zero condition.

On any one of these slices, every degree-\((s-2)\)
evaluation row in \(W\) lies in the span of the other
rows on that same slice. Otherwise there would be a
polynomial \(p_0\) of degree at most \(s-2\) nonzero at
one point \(x_0\) and zero at all other points of that
slice of \(W\). For each bit \(i\), the multilinearization
of \((x_i-(x_0)_i)p_0(x)\) would vanish on the whole
slice of \(W\), hence identically by the higher rank
statement. This would force \(p_0\) to be supported only
at \(x_0\) on the full \(x\)-cube, which requires
degree \(12L+20\). A fixed tag does not increase the
degree of a mixed feature, so the row-span conclusion
also holds for the moments on the entire tagged \(W\).

Therefore there is a rational vector \(a\) supported on
\(W\), nonzero at every point of \(W\), orthogonal to
all degree-\((s-2)\) moments. Each coordinate is nonzero
somewhere in that rational kernel by the row-span
statement. A rational kernel basis combined with
successive powers of an integer parameter avoids the
finitely many coordinate zeros. Extend \(a\) by zero
to the full \(r_0=12L+22\) tagged bits. Multiplication
by their full parity turns \(a\) into a nonzero rational
multilinear polynomial \(P\) of degree at most
\(r_0-s+1\). Its Walsh frequencies are complements
of frequencies of \(a\), which have degree at least
\(s-1\). The Boolean zero set of \(P\) is exactly
the support of \(Q\).

Add three dummy bits to the base, so \(r=r_0+3=12L+25\)
and \(d=r-(s+1)-1=7L+17\). The base domain \(Z_*\) is
the support of \(Q\) times the three-bit cube, still
the zero set of \(P\) of degree at most \(d\).
Take \(n=2^d\) so \(d=\lceil\log_2 n\rceil\), and let
\(B=2^{n-r}\). Choose \(K=n-r-3\). For large \(L\),
\(1\le K\le129^L\) since \(129/128>1\).
Then \(C=|c|=2^K=B/8\) and \(\|Q\|_\infty<4C=B/2\).

An integral kernel vector \(w\) for the degree-\(d\)
moments on \(Z_*\), extended by zero and multiplied by
the full \(r\)-bit parity, is an integer-valued polynomial
\(R\) of degree at most \(s+1\) vanishing on \(W\) times
the dummy cube. Its nonempty dummy Walsh components
have degree at most \(s\) in the other variables
and vanish on \(W\). Hence \(R\) ignores the dummy
bits, and (1) gives an integer \(\lambda\) with
\[
 \widehat{R(\cdot,1,0)}(S)=-\lambda c\eta/2 .\tag{2}
\]
The reference vector \(g=\chi_{[r]}Q|_{Z_*}\) is an
integer kernel vector. After parity multiplication
its branch \(10\) has coefficient \(-c\eta/2\) at \(S\).
Here coefficients on a branch average over the whole
branch, using value zero outside \(Z_*\).

## Reachability and actual repair distance

Take \(Z=Z_*\times\{0,1\}^{n-r}\), still the zero set of
\(P\). On tag \(10\) exactly half the non-tag inputs
are in \(Z_*\), so \(|Z|\ge N/8\). Partition the free
cube into cosets of a binary linear subspace of size
\(J=2^{O(\log^2 n)}\) uniform on every set of at most
\(d\) bits. For example, evaluate a degree-\((d-1)\)
polynomial with uniform coefficients at distinct points
of a binary field of size \(O(n)\), and take a nonzero
binary linear coordinate of each evaluation. The seed
map is linear and Vandermonde interpolation gives
joint uniformity. Take \(b_0\) to be a nonzero linear
functional on the quotient, constant on cosets and one
on half of them. Its moments equal those of the
constant table \(1/2\).

For \(x\in Z_*\) round halfway along the kernel,
\[
 u_x=J\left\lfloor g_x/(2J)\right\rfloor,\qquad
 e_x=u_x-g_x/2,\qquad |e_x|\le J.
\]
Change \(|u_x|/J\) cosets in the required direction
on each fiber to obtain a Boolean table \(b_1\).
There is room because \(|u_x|\le B/4+J<B/2\).
The shift on a mixed monomial \(x^A y^T\) is
\(2^{-|T|}\sum_x x^A u_x\). Replacing \(u_x\) by \(e_x\)
does not affect this shift because \(g\) is in the kernel.
The real table \(e_x/B\), constant on each fiber,
therefore realizes it with supremum at most
\(J/B\le\epsilon\beta\). Also \(1/2+e_x/B\) gives
\(b=A_Zb_1\) with entries in \([\beta,1-\beta]\)
in its fractional representative. This establishes all
target hypotheses.

For any Boolean realization of \(b\), let \(v_x\)
be the change in the number of ones on its fiber
relative to \(b_0\), extended by zero off \(Z_*\).
The base-only moments give \(v-u=w\) in the integer
kernel. Multiplying by full base parity and taking
the branch \(10\) Walsh coefficient at \(S\) yields
a number differing by at most \(J\) from
\[
 -(\lambda+1/2)c\eta/2
\]
by (2) and the rounding bound. Its absolute value is
at least \(C/4-J\) since \(\lambda\) is an integer.
A uniform Walsh coefficient is bounded by the average
absolute value. Every changed fiber requires at least
\(|v_x|\) flipped inputs, including for a realization
which does not respect the cosets. Thus the number
of flips is at least
\[
 \sum_{x\in Z_*}|v_x|
 \ \ge\ 2^{r-2}(C/4-J)
 \ =\ N/128-2^{r-2}J
 \ \ge\ N/256
\]
for sufficiently large \(L\).

## The same target has a small circuit representative

Order the free cosets by the integer represented by any
linear quotient address. Choose the baseline to be its most
significant bit. On the fiber over \(x\), choose the final
\(B/(2J)+u_x/J\) cosets in that order for \(b_1\).
This implements exactly the specified number of coset changes
from the baseline. A circuit computes the quotient address
with \(O(n^2)\) two-input XOR gates. It compares this address
to a hardwired threshold for each base point, then selects
using equality to that base point. This costs \(O(n2^r)\)
additional gates over a full two-input Boolean basis. Since
\(r=12L+25\) and \(\log_2 n=7L+17\), the total is
\(O(n^{19/7})\). This profile thus supplies a counterexample
to a universal sparse repair around the prescribed initializer,
while admitting a circuit far below the decoder size cap.

## Reproducing the finite checks

[GuardedMomentLabels.lean](GuardedMomentLabels.lean) checks all
129 label weights, distinctness, all adjacent union conditions,
and the final guard. [RareMomentAmplifier.lean](RareMomentAmplifier.lean)
checks the carrier recurrence, independently of the labels.
[ParityHalfFrequencies.lean](ParityHalfFrequencies.lean) checks
the degree and frequency restrictions from the parity pairing.
[ProjectedHalfwayRepair.lean](ProjectedHalfwayRepair.lean) proves the
last scalar lower bound for a bounded statistic of an integral
halfway repair. The degree conversion, the tag construction and
the asymptotic counterexample are proved in the text above.
The coefficient-relay mechanism is related to the ill-conditioned
Boolean evaluation matrices in
[Babai, Hansen, Podolskii and Sun](https://www.mathnet.ru/php/archive.phtml?wshow=paper&jrnid=im&paperid=9113&option_lang=eng).
