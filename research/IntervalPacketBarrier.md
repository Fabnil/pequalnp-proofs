# Exponential interval cost for exact packet synthesis

Let \(a\ge 3\), \(n=2^a-1\), and \(D=2^{a-1}\). The strict majority
table \(f(x)=1[|x|\ge D]\) has a full-binary circuit of size
\(O(n\log n)\). Its zeroth and first AND moments force every Boolean
table with the same moments to equal \(f\).

An affine packet layout is an affine bijection
\(\mathbb F_2^h\times\mathbb F_2^{n-h}\to\mathbb F_2^n\).
Fixing the second argument gives one packet. Use any affine packet
layout and order the packets by the binary value of that second
argument. Partition the packet indices into consecutive intervals.
On each interval use one Boolean template of algebraic degree at most
\(R\) over \(\mathbb F_2\), evaluated on the physical input. The templates
can involve all input coordinates.

**Theorem.** Put \(k=R+1\). If \(k\le D/2\) and \(k+1\le n-h\),
every such interval representation of the majority profile requires
at least \(2^{n-D-h-1}\) intervals. If a representation has exceptional
packets or individual rows with separately prescribed arbitrary values,
then the number of intervals plus the number of exceptions is at least
\(2^{n-D-h-1}\). For fixed \(R\) this improves to
\[
   \Omega_R\bigl(2^{n-h}/n^{2^R}\bigr).
\]

For \(h=O(\log^2 n)\) the lower bounds are exponential. A pure Walsh-mode
packet has a degree-one template, with either output sign allowed.
Arbitrary templates on \(r\) linear bits have degree at most \(r\),
so the first bound also applies when the template rank grows with \(n\).
The theorem is a bound on interval count in this specified representation.
Majority itself uses one small ordinary circuit.

## The exact profile forces the table

The integer affine score \(p(x)=2|x|-2D+1\) never vanishes.
For a competing Boolean table \(g\), each summand of
\(\sum_x (f(x)-g(x))p(x)\) is nonnegative and is positive
whenever the labels differ. Equality of the zeroth and first moments
makes the sum vanish. Computing the binary Hamming weight with
successive adders and comparing to \(D\) gives the stated circuit size.

## Mixed differences of majority

All algebraic degrees and sums in this section are over \(\mathbb F_2\).
The polynomial of majority is the elementary symmetric polynomial
\[
   e_D(x)=\sum_{S\subseteq[n],\ |S|=D}\prod_{i\in S}x_i.
\]
Indeed its value at Hamming weight \(w\) is \(\binom wD\bmod 2\).
Using \((1+X)^{2^j}=1+X^{2^j}\), this is the highest binary bit of
\(w\) for \(0\le w\le n=2D-1\).

Write \(\Delta_u f(x)=f(x+u)+f(x)\). An iterated difference in
\(k\) directions has algebraic degree at most \(D-k\).
We show it is nonzero whenever the directions are independent
modulo the all-ones vector.

Give \(V=\mathbb F_2^n\) the alternating form
\[
 \omega(x,y)=\bigl(\textstyle\sum_i x_i\bigr)
             \bigl(\textstyle\sum_i y_i\bigr)+\sum_i x_i y_i.
\]
Its radical is exactly the span of the all-ones vector.
Testing against each unit vector gives \(x_i=\sum_j x_j\) for
every radical vector. Conversely the all-ones vector satisfies these
equations since \(n\) is odd.

For \(D\) vectors \(u_1,\ldots,u_D\), let \(\Omega(u_1,\ldots,u_D)\)
be the sum over perfect matchings of the argument positions of
\(\prod_{\{i,j\}}\omega(u_i,u_j)\). This is multilinear. If two arguments
coincide, matchings joining the equal arguments give zero. All other
matchings cancel in pairs by swapping the two argument positions.
Thus \(\Omega\) is alternating. On any tuple of distinct standard
basis vectors all off-diagonal pairings are one, so its value is
the parity of \((D-1)!!\), which is one.

The full \(D\)-fold difference of \(e_D\) is constant and has this same
alternating multilinear form as a function of its directions.
To see this, expand \(e_D(x+\sum_j t_j u_j)\) and sum over
all \((t_1,\ldots,t_D)\in\mathbb F_2^D\). Only terms involving all
\(D\) variables \(t_j\) survive. Their total degree is \(D\), so each
variable occurs once and no term of the expansion uses \(x\).
If two directions coincide the corresponding pair of differences
annihilates every function. On distinct standard basis vectors,
exactly the monomial supported on those directions survives.
The full difference equals \(\Omega\) by multilinearity on basis tuples.

Now work in the quotient of \(V\) by the radical, which has
\(D-1\) symplectic pairs. The span of the given \(k\) directions in
that quotient has \(p\) independent symplectic pairs and an isotropic
radical of dimension \(k-2p\). Split off those \(p\) pairs using
orthogonal complements. In the remaining nondegenerate space,
choose one vector of the isotropic radical and a partner paired to
one with it. Subtract suitable multiples of the chosen vector from
the other isotropic basis vectors to make them orthogonal to the
partner. The remaining isotropic span then lies in the orthogonal
complement of the new pair. Repeating extends to a symplectic
basis of the quotient adapted to the given span. The adapted directions occupy \(k-p\le k\le D/2\) pairs.
Choose \(D/2\) pairs containing all these directions and fill in the
missing \(D-k\) vectors by the other members of those pairs. Exactly
one perfect matching contributes, so \(\Omega=1\). Changing the first
\(k\) vectors from the adapted basis back to the original basis
multiplies this value by their determinant, which is one in
\(\mathbb F_2\). The full difference is therefore nonzero, proving
that the initial \(k\)-fold difference is nonzero.

A nonzero polynomial of algebraic degree at most \(j\) on
\(\mathbb F_2^n\) is nonzero at at least \(2^{n-j}\) inputs.
Induct on \(n\), writing it as \(b(x')+x_n c(x')\).
If \(c=0\) the support occurs twice. Otherwise each input with
\(c(x')=1\) contributes one point and \(\deg c\le j-1\).
In our setting the mixed difference thus has support at least
\(2^{n-D+k}\).

## Charging the interval boundaries

The directions corresponding to the \(k+1\) lowest packet bits
span a \((k+1)\)-dimensional space. Its image after quotienting by the
radical has dimension at least \(k\). Take \(k\) directions from
this space that are independent modulo the radical.

Partition the packet order into aligned blocks of \(2^{k+1}\)
consecutive packets. Translation by any of the chosen directions
stays within the same block. If a block has no interval cut in its
interior and no exceptional row, then its labels agree throughout
with one degree-at-most-\(R\) template. Its mixed difference vanishes
because \(k=R+1\).

The support of the mixed difference is contained in the affected
blocks. Each has \(2^{h+k+1}\) physical rows. At least
\(2^{n-D+k}/2^{h+k+1}=2^{n-D-h-1}\) affected blocks are needed.
One interval cut or exception can affect at most one block.
The Lean file verifies this boundary counting step and locality of
mixed differences. The symplectic construction and degree estimates
are proved above.

## Sharpening for a fixed degree bound

For the \(k\) chosen directions, group original coordinate positions
by their \(k\)-bit pattern along the directions. For a pattern
\(p\in\mathbb F_2^k\), let \(N_p\) be the group size and let \(W_p\)
be the signed Hamming sum \(\sum_{i\text{ in group }p}(-1)^{x_i}\).
The majority labels on the \(2^k\) translates indexed by \(t\) are
determined by the signs of
\[
   \sum_p (-1)^{p\cdot t} W_p.
\]
The signed sums never vanish since \(n\) is odd. For some \(x\)
this sign pattern gives nonzero mixed difference.

Fix one such sign pattern and the signs \(\sigma_p\) of its
witnessing \(W_p\). Put
\(W_p=\sigma_p(\epsilon_p+2z_p)\) with
\(\epsilon_p=N_p\bmod2\) and \(z_p\ge0\) integral. Zero can be
assigned either sign. The desired sign pattern imposes finitely
many linear integer inequalities in \(z\) with coefficient and
right-hand-side choices depending on \(k\) alone. Choose a
coordinatewise minimal feasible \(z'\) below the witness \(z\).
The reduced value still satisfies all bounds \(|W'_p|\le N_p\).
For fixed \(k\) there are only finitely many such systems. Each has
finitely many coordinatewise minimal feasible integer vectors by
Dickson's lemma. Thus the entries \(W'_p\) have an absolute bound
depending only on \(k\).

Under a uniform input, the \(W_p\) are independent signed sums. An
attainable value bounded by a constant has probability at least
\(c_k(n+1)^{-1/2}\) in every nonempty group, by the central
binomial coefficient bound and the bounded-distance ratio of
binomial coefficients. Empty groups contribute probability one.
There are at most \(2^k\) groups, so the mixed difference is nonzero
on \(\Omega_k(2^n/n^{2^{k-1}})\) inputs. Charging the same blocks
gives the strengthened interval bound.
