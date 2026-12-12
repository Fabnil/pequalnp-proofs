# Large moves within an exact Boolean moment fibre

There are unbounded \(n\) and Boolean profiles of order
\(d=\lceil\log_2 n\rceil\) whose Boolean realizations cannot be
connected by moves changing fewer than \(2^{n-O(\log^2 n)}\) entries.
Every intermediate table must realize the same exact profile.
The construction gives two realizations in adjacent classes of
a primitive integer invariant. Both have quasipolynomial-size
full-binary circuits.

## The integer invariant

Use the [guarded coefficient chain](https://github.com/Fabnil/pequalnp-proofs/blob/aa45c717935a19d3598a77e3d4901b4157226344/research/DenseMomentRepairRefutation.md)
with \(r=12L+25\) base bits, \(d=7L+17\), \(n=2^d\) and \(f=n-r\)
free bits. Write \(B=2^f\). For each chain suffix length
\(1\le k\le129^L\) it gives a base domain \(Z_*\) cut out by
a degree-\(d\) polynomial \(P\), and an integer kernel vector \(g\)
for the degree-\(d\) moments on \(Z_*\). These facts in the prior
construction hold before its choice of suffix length.

Put \(C=2^k\). The chain has \(\|g\|_\infty<4C\).
After multiplication by full base parity, the designated Walsh
coefficient of \(g\) on tag \(10\) has absolute value \(C/2\).
For every integral moment kernel vector \(v\) on \(Z_*\), that
coefficient is an integer multiple of its value on \(g\).
The averages use the whole \(2^{r-2}\)-row tag slice and extend
the vectors by zero off \(Z_*\). Write \(\lambda(v)\) for the
integer multiple, so \(\lambda(g)=1\).

On \(Z=Z_*\times\{0,1\}^f\) start with a free-parity table \(z_0\).
It has the moments of the half table on every free fibre since
\(f>d\), giving relative slack \(1/2\) everywhere on \(Z\).
Off \(Z\), set \(z_0=\mathbf1[P>0]\). Its global polynomial-weighted
moment \(\sum P z_0=\sum \max(P,0)\) is maximal, and any word
with that moment must have the same labels off \(Z\).

For any Boolean word \(z\) of the same full profile let
\(v_x=\sum_y(z(x,y)-z_0(x,y))\) on \(Z_*\), zero elsewhere.
Equal base-only moments put \(v\) in the integral kernel.
Then \(\lambda(v)\) is an invariant label of \(z\).
The difference between words of different labels has designated
coefficient of magnitude at least \(C/2\). A Walsh coefficient
has magnitude at most the mean absolute value of its entries.
Absolute fibre count changes are bounded by actual flips, so
a move between different labels costs at least
\[
2^{r-2} C/2=2^n C/(8B)
\]
flips. This applies to all Boolean realizations of the profile.
[Lean checks the forcing off the zero set and the signed Hamming bound](MomentFiberMove.lean).

## Realizing the adjacent class exactly

Let \(M_f=\sum_{j\le d}\binom fj\). Choose \(k\) such that
\(B/(32M_f)< C \le B/(16M_f)\). This is an available chain
length for large \(L\) because \(129>128\).
For each \(x\in Z_*\), prescribe a change to the free profile
of \(g_x m_f(0)\), with \(m_f(0)\) the moment column of the
all-zero free input. The real table
\[
y\longmapsto \frac12+\frac{g_x}{B}\sum_{|T|\le d}\chi_T(y)
\]
has the prescribed moments by Walsh orthogonality.
Its entries lie in \([1/4,3/4]\) since \(|g_x|M_f/B\le1/4\).
The moments are integral by parity and the integer target.
The [full-cube parity reserve](https://github.com/Fabnil/pequalnp-proofs/blob/324a0614b247e6429b388924918bc4ad364032f4/research/ParityBankMomentRepair.md)
therefore supplies a Boolean realization of size
\(2^{O(\log^2 n)}\) on this free fibre.

Assemble the fibre realizations into \(z_1\). Nonconstant
free monomials have no change on any fibre because they
vanish at the free origin. Base-only changes cancel because
\(g\) is in the base moment kernel. Thus every degree-\(d\)
moment is unchanged. The base count difference is exactly
\(g\), so \(z_0,z_1\) realize labels zero and one respectively.
[Lean checks the finite lifting step](MomentFibreLift.lean).
The threshold for changing the label exceeds
\(2^n/(256M_f)=2^{n-O(\log^2 n)}\).
Selecting among \(2^r\) free-fibre circuits on the base
bits and hardwiring the forced labels keeps the overall
size quasipolynomial.

More generally a chain power \(C\le B/(16M_f)\) in range
gives at least \(\lfloor B/(16M_f C)\rfloor+1\) components
when each move has fewer than \(2^n C/(8B)\) flips.
Apply the same construction with target changes \(jg\)
for all integers \(0\le j\le B/(16M_f C)\).
This lower bounds the move sizes in any universal Markov
basis for the bounded Boolean tables at log moment order.
