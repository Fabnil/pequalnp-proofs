# Exact sparse moment repair with a parity reserve

Write `X={0,1}^n` and identify it with `F_2^n`. For a set of coordinates
`S` write `m_S(x)=prod_{i in S} x_i`, including `m_emptyset=1`.
Only moments of order at most `t` are used. Write `m(x)` for that
feature vector and `M=sum_{j<=t} binom(n,j)` for its length. For a
table `z`, its profile is `sum_x z(x)m(x)`. In the asymptotic
applications below `t=ceil(log_2 n)` and `M=2^{O(log^2 n)}`.

## Fresh affine stencils

Let `r=ceil(log_2(4M))`, so `4M <= 2^r < 8M`, and
`L=2^r-1`. Let `B` be forbidden rows, with
`2^r (|B|+1) <= 2^{n-2}`. For *any* apex `x`, possibly in
`B`, there are `L` distinct rows outside `B` representing
`m(x)` as a signed sum. The same is true for `-m(x)`.

Choose a uniform linear map `A:F_2^r -> F_2^n`. For any
nonzero `s`, the image `x+As` is uniform in `X`.
The probability that one of them belongs to `B union {x}` is
at most `L (|B|+1)/2^n <= 1/4`. Excluding an additional
occurrence of `x` ensures `A` is injective. For a fixed
nonzero `a in F_2^r`, each nonempty `S` of size at most
`t` has `A^T 1_S` uniform. Therefore the probability that
`A^T 1_S = a` for any such `S` is at most `M/2^r <= 1/4`.
The empty subset has image zero, which is already excluded.

The restrictions of Walsh characters of order at most `t` to
`x+A s` are signed characters with frequencies `A^T 1_S`.
Orthogonality to the character with frequency `a` gives

$$
\sum_{s\in\mathbb F_2^r}(-1)^{a\cdot s}m(x+As)=0.
$$

Here expanding each AND monomial in Walsh characters preserves the
degree bound. Removing the apex term proves the signed representation.
Every coefficient of the representation is exactly `+1` or `-1`.

## Stencils with signs allowed by the initial Boolean table

Fix a parity `p(x)=ell dot x` of weight greater than `t`,
with signs `eta(x)=(-1)^p(x)=1-2p(x)`. Use
`a=A^T ell` in the preceding random construction. For every
`|S|<=t`, including the empty set, the vector
`ell+1_S` is nonzero, so the probability of a frequency
collision is still at most `M/2^r`. Therefore one can
choose `A` with the same forbidden-row bound and

$$
\sum_{s\in\mathbb F_2^r}\eta(x+As)m(x+As)=0.
$$

A genuine Boolean flip at row `y` on a table that initially
agrees with `p` changes its profile by `eta(y)m(y)`.
The last identity represents the opposite sign
`-eta(x)m(x)` by `L` such flips, avoiding the forbidden
rows and the apex. To represent the other sign
`eta(x)m(x)`, first use the negative of the last identity
off the apex. Its terms are all of the form
`-eta(y)m(y)`. Replace each term by a new stencil of the
first kind, adding all previously used flip rows to the
forbidden set. The intermediate apices are never required
to be flip rows. Thus either sign of any apex column costs
at most `L^2` genuine, distinct flips.

For an arbitrary integral desired profile change `Delta`,
put

$$
b_T=\sum_{S\supseteq T,\ |S|\le t}
 (-1)^{|S\setminus T|}\Delta_S\qquad(|T|\le t).
$$

Möbius inversion gives `Delta=sum_T b_T m(1_T)`. Moreover,
`sum_T |b_T| <= sum_S 2^{|S|}|Delta_S|`. Execute one
stencil for each of these signed units. This gives signed
repairs of size at most `L sum_T |b_T|`, and genuine flips
on a parity baseline of size at most `L^2 sum_T |b_T|`.
A sufficient simultaneous condition including all used rows
and arbitrary initial holes `H` is

$$
2^r\bigl(|H|+L^2\textstyle\sum_T |b_T|+1\bigr)\le 2^{n-2}.
$$

For example if `max_S |Delta_S| <= 2^{3n/4}` and
`|H| <= n^C` for fixed `C`, the condition holds for
large `n` and `t=ceil(log_2 n)`. The total flips are
at most `2^{3n/4+O(log^2 n)}`. The initial table on
the chosen rows must agree with the prescribed parity
for the Boolean version. An arbitrary Boolean table
can require different flip directions.

## Quasipolynomial circuits for quantitatively interior profiles

Suppose an integral profile `mu` admits a real witness
`y:X->[epsilon,1-epsilon]` with exactly that profile, where

$$
\epsilon\ge 512 M^6/2^n .
$$

At `t=ceil(log_2 n)`, for every sufficiently large `n`,
there is a Boolean table with profile `mu` and a
`2^{O(log^2 n)}`-gate circuit.

**Reserve.** For each `|T|<=t` and each sign, preallocate
`M^2` copies of the parity-aligned representation of a signed
unit column `m(1_T)`. Build them all with disjoint actual
flip rows. There are at most `2M^3` representations and
at most `128 M^5` total rows in the reserve `R`.
The forbidden-row condition is satisfied at every stage
since `M=2^{O(log^2 n)}`. A residual whose every coordinate
has magnitude at most `M` has all Möbius coefficients
of magnitude at most `M^2`, so the bank covers every
possible such residual.

**Fractional feasibility after freezing the reserve.**
Use the Walsh vector `chi(x)` through degree `t`, and
the normalized Gram matrix of surviving rows

$$
G=2^{-n}\sum_{x\notin R}\chi(x)\chi(x)^T.
$$

With `rho= M|R|/2^n`, orthogonality on the full cube
and the row norm squared `M` give `||I-G||<=rho`.
Freeze the table on the reserve to `p` and compensate on
its complement by adding `chi(x)^T G^{-1}d`, with

$$
d=2^{-n}\sum_{x\in R}\chi(x)(y(x)-p(x)).
$$

The compensation preserves all moments and has pointwise
absolute value at most `rho/(1-rho)<=epsilon/2` for large
`n`. Hence on the complement the desired residual profile
is feasible and the column vectors there span dimension `M`.

**Rounding with a short comparison circuit.**
Index rows by their input integers `j(x)` and use the
linear-programming objective `c_x=B^{j(x)}`, with integer
`B>(M+1)M!`. Work on the complement of `R`, with equality
constraints for the profile after freezing the reserve.
At a dual optimum `lambda`, ties are the rows with
`lambda dot m(x)=c_x`. If their span is not full, vary
`lambda` along a nonzero vector orthogonal to their span.
The dual objective is affine with slope zero near the
optimum in both directions along this line. There is a
first new tie in at least one direction because all the
column vectors span dimension `M`. Move to that tie,
retaining all old ties and increasing their rank. Thus
one can choose an optimum with `M` independent ties,
say at `u_1,...,u_M`.

By Cramer's rule, for any input `x` off the reserve,

$$
\lambda\cdot m(x)=\frac{\sum_i a_i(x)B^{j(u_i)}}{D},
$$

where `D` is a nonzero signed determinant of magnitude at
most `M!`, and each integer `a_i(x)` is a linear form
in the `0/1` monomials with fixed integer coefficients.
Each `|a_i(x)|<=M!` by the determinant bound. For a row
other than the chosen ties, the sign of
`c_x-lambda dot m(x)` follows from the largest exponent
with a nonzero coefficient and the sign of `D`. The base
ensures that the highest term dominates all smaller terms
when the exponents are distinct. There are no further ties.
The huge numbers `B^{j(x)}` never have to be represented
in the circuit. Evaluate the monomials and the integer
coefficients, find the largest relevant index, and read
the sign. Every arithmetic word has length `O(M log M+n)`.
The resulting Boolean threshold comparison has size
polynomial in `n,M`. By complementary slackness, its
value outside the ties agrees with the original optimal
fractional LP table. Round the `M` ties arbitrarily.

All profile discrepancies now are integers of absolute
value at most `M`. Use the precomputed reserve to fix
them exactly. The reserve still has its initial parity
labels before these flips and all its correction rows
are distinct. Testing membership in the reserve and
changing a hard-wired set of its labels take size
`O(n|R|)`. This proves the claimed quasipolynomial
bound under the quantitative interior hypothesis.

## Scope for the Desk moment problem

[The exact full-binary task](https://opengoat.com/c/pnp/t/9df9d6d823288ee0355f4660c8731c175edb80152cf69febd72ad115d29da883.json)
requires all Boolean profiles. The [no-weak-separator branch](https://opengoat.com/c/pnp/t/94ae02b20877fbc363982e8feb9f2c16e3f29a3fc86674c9037e06c0a9fb51c7.json)
does not stipulate the quantitative slack used here.
The [arbitrary zero-set question](https://opengoat.com/c/pnp/t/cd089eb69ce844671873c936f99568610e06f3170a34cbf37228372bd26fc16a.json)
also requires stencils within that zero set. The construction
applies on a whole free subcube with arbitrary small
punctures. To apply it to general zero sets one needs
a replacement for the uniform fresh-row argument.

## A qualitative-interior example with much smaller slack

Assume `n>2t+1`.. Split off `t+1` free coordinates, leaving
`a=n-t-1` prefix coordinates. Define `z` to equal parity on
the free bits when the prefix has weight at most `t`, and
to equal one otherwise. There is no degree-at-most-`t`
nonzero weak sign separator for this table. Indeed on every
such free cube a sign-compatible polynomial `q` has
nonnegative correlation summands with signed parity. Their
sum is zero by exact Walsh orthogonality. Thus `q` vanishes
on that free cube. For any fixed free assignment, the
prefix points of weight at most `t` determine every
degree-at-most-`t` polynomial, by Möbius inversion.
Consequently `q` vanishes everywhere.

On the other hand take the nonnegative prefix polynomial
`p=sum_{|S|=t} m_S`, summing over the prefix coordinates.
Any fractional witness to the moments with slack `epsilon`
obeys

$$
\epsilon\sum_x p(x)
 \le \sum_x p(x)(1-y(x))
 =\sum_x p(x)(1-z(x)).
$$

The sum on the right is `binom(a,t) 2^t`, since within
the low-weight prefix region only its weight-`t` layer
has nonzero `p`, where `p=1`. The sum of `p` on all
inputs is `binom(a,t) 2^{n-t}`. Thus
`epsilon<=2^{2t-n}`, below the sufficient quantitative
bound of the reserve argument for large `n` and
`t=ceil(log_2 n)`. The example's table itself has a small
circuit. It isolates the missing implication from
qualitative to quantitative slack.

## Gate accounting if negations are counted separately

The Desk task uses the full binary basis, so every
two-input operation costs one gate. The construction
also compiles into AND and OR circuits with at most
`ceil(log_2(n+1))` NOT gates and a polynomial increase
in the total gate count.

First compute every monotone threshold of the total
Hamming weight and every threshold of the weight with
one input removed. A counting dynamic program using AND
and OR has polynomial size. Let `h=ceil(log_2(n+1))`.
Extract the weight's binary digits from most significant
to least significant. The highest bit is a threshold,
so one NOT gives its complement. For a lower digit, the
prefix equalities are conjunctions of already available
dual-rail higher digits. Under a fixed prefix, the next
digit is one exactly if the weight meets that prefix's
midpoint threshold. OR over the prefixes and spend one
NOT on this new digit. This uses `h` NOT gates total,
and both signs of every total threshold now follow by
OR of weight equalities.

For input coordinate `i`, let `T_j^{(-i)}` mean that the
other inputs weigh at least `j`, and `T_{j+1}` mean that
all inputs weigh at least `j+1`. The complement of the
input bit is now available as

$$
\bigvee_{j=0}^{n-1} \bigl(T_j^{(-i)}\wedge \neg T_{j+1}\bigr).
$$

When the input is zero choose `j` equal to the weight of
the others. When the input is one, the two indicated
inequalities cannot both hold. Compute both output rails
of every subsequent gate by its two genuinely monotone
DNFs in the four input rails. No more NOT gates are
needed. This counts negations explicitly at the stated
budget. Smaller NOT budgets require a separate
argument for the comparison and repair circuits.

## Affine zero sets

The same construction applies intrinsically on an affine subspace
`Z` of Boolean dimension `f`, with `f` large compared to the
logarithm of the number of moments. Identify `Z` with `F_2^f`.
The Walsh characters through degree `t` on the original cube
restrict to signed characters on `Z`. Keep just one representative
of each distinct intrinsic frequency in a set `Lambda`, with
`m=|Lambda|<=M`. Exact equality of the intrinsic character profiles
is equivalent to equality of all original AND moments on `Z`.
These intrinsic character vectors `w(u)` have orthonormal coordinate
functions for uniform `u`. Choose a parity frequency outside
`Lambda`, and build the same fresh stencils in `F_2^f`.

The coordinate Möbius inversion is replaced by a bounded integer
lattice calculation. Let `L_Z` be the lattice generated by
the integer character columns `w(u)`. A random linear map
`A:F_2^r->F_2^f` separates all the frequencies in `Lambda`
when `Q=2^r>=4m^2`, by a pairwise collision union bound.
For each frequency `lambda`, orthogonality on this small
space gives the vector `Q e_lambda` as a signed sum of
`Q` columns `w(As)`. Hence `Q Z^m` lies in `L_Z`.
The quotient `L_Z/(Q Z^m)` is generated by at most
`m log_2 Q` columns: keep adding a column outside the
subgroup already generated, which at least doubles its
size at each step. Coefficients in this quotient may
be reduced modulo `Q`.

For any desired `Delta` in `L_Z` with coordinate
magnitudes at most `H`, first represent its residue
using those fixed generators, with coefficients below
`Q`. Subtracting this representation leaves a vector
divisible by `Q` with coordinate magnitudes at most
`H+m Q log_2 Q`. Use the fixed formulas for `Q e_lambda`
on the remaining multiples. This produces a signed list
of length at most `mH+O(m^2 Q log Q)` using only
polynomially many fixed apices. On a parity baseline
the same one-level or two-level replacement makes every
listed sign allowable.

In particular, at the LP rounding stage the residual is
a difference of two integral Boolean profiles, so it
lies in `L_Z` and has `H<=m`. A polynomial-size bank
suffices for every such residual. If the target profile on
`Z` has enough quantitative interior slack to freeze that
bank, the Gram compensation and LP comparison proof give
a quasipolynomial circuit on `Z`. The LP coefficient
bound also holds for character columns, whose entries are
now `+1` and `-1`. Membership in `Z` and its affine
coordinates have polynomial-size XOR circuits. This
handles structured affine vanishing loci with quantitative
slack. A general zero set of a bounded-degree real
polynomial need not have that structure.

## Verification and related work

[AffineMomentRepair.lean](AffineMomentRepair.lean) checks Walsh
annihilation on an affine stencil and the exact profile change
under Boolean flips from the parity baseline.
[DominantPowerSign.lean](DominantPowerSign.lean) checks sign
determination by a dominating integer power. The bank construction,
LP argument and circuit accounting are proved in text.

[Diakonikolas and Kane](https://arxiv.org/abs/1811.03491) study
reconstruction from low-degree Chow parameters, including robust
approximation by bounded real-valued functions. The result above
constructs an exact Boolean realization of an integral moment
profile given quantitative interior slack. The size bound is
nonuniform in the number of input bits.
