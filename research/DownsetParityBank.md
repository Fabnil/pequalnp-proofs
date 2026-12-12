# Exact logarithmic moments on large downset zero sets

Identify an input with its support in `[n]`. For `S ⊆ [n]` let
`m_S(x) = 1_{S ⊆ x}`. The order-`d` moment profile of a table `y` on a
domain `Z` is `A_Z y = (sum_{x in Z} y(x)m_S(x))_{|S|≤d}`. Set
`K = sum_{j≤d} binom(n,j)`. In the applications `d=ceil(log₂ n)` and
`K=2^{O(log² n)}`. All circuits below are nonuniform Boolean circuits
with arbitrary two-input gates, unrestricted depth and fan-out. The
input has `n` bits. A bound on the circuit for the domain indicator is
stated separately when the table must be extended outside `Z`.

## Downset theorem

Let `Z` be a nonempty downset. Assume that for every `T in Z` with
`|T|≤d` there is `U in Z` containing `T` with `|U|≥f`, where

$$
f>d,\qquad 2^f\ge8192K^6.
$$

Let `μ` be an integral moment vector which has a real witness
`y:Z->[ε,1−ε]`, for

$$
\epsilon\ge \frac{512 K^8 4^d}{2^f}.
$$

Then `μ` is realized on `Z` by an `n`-input Boolean circuit of size
`poly(n,K)`. The circuit can be extended by any prescribed `n`-input
circuit off `Z` using one test of the domain indicator. The theorem
allows a different coordinate cube through each `1_T`, with all the
reserve rows counted together. The only data stored by the circuit
are tie addresses, bounded integer coefficients and reserve addresses.

### Integer coordinates and reserve rows

Use only `D={S in Z:|S|≤d}` as moment coordinates, with `M=|D|≤K`.
Every other order-`d` monomial vanishes identically on `Z`. These
`M` coordinates are independent, because their square evaluation
matrix on the rows `1_T`, `T in D`, is triangular in any linear
extension of inclusion, with diagonal `1`. For an integral residual
`Δ` the coefficient of the column `m(1_T)` in its integer expansion is

$$
b_T=\sum_{S\in D:\;S\supseteq T} (-1)^{|S\setminus T|}\Delta_S.
$$

Indeed at the coordinate `R` the coefficient of `Δ_S` in the proposed
expansion is zero unless `R⊆S`. In that case it equals the alternating
sum over the Boolean interval `[R,S]` and is `1_{R=S}`. Downward
closure gives the whole interval and is essential to this argument.

Reserve a signed flip representation for either sign of every anchor
`m(1_T)`, with `M²` disjoint copies per sign and anchor. The common
Boolean reserve table is full parity `π(x)=|x| mod 2`.

Here is the local construction, including the disjointness condition.
At anchor `T`, choose one admissible `U` and work inside the coordinate
cube `2^U`, which lies in `Z`. Let `q=ceil(log₂(4K))`, so
`4K≤2^q<8K`, and let `L=2^q−1`. If `B` is the set of globally
forbidden rows and `a` any apex in this cube, choose a uniform linear
map `A:F₂^q→F₂^U`. For each nonzero `s`, `a+As` is uniform in `2^U`.
The probability of a non-apex image hitting `B union {a}` is at most
`L(|B|+1)/2^{|U|}`, at most `1/4` if
`2^q(|B|+1)≤2^{f−2}`. Avoiding the extra occurrence of `a` also gives
injectivity of `A`. Under the same random choice, for every character
`χ_S` with `|S|≤d` on `2^U`, its frequency under `A` collides with that
of full parity with probability `2^{-q}`. The difference of the
frequencies before applying `A^T` is nonzero since `|U|>d`.
There are at most `K` such characters, so the collision probability
is at most `1/4`. The character expansion of each AND monomial now
gives

$$
\sum_{s\in\mathbb F_2^q}(-1)^{\pi(a+As)}m(a+As)=0.
$$

A Boolean flip at `x` from `π` contributes `(-1)^π(x)m(x)`. This
identity gives the negative of the allowed sign at the apex using
`L` allowed flips elsewhere. To represent the allowed sign at the
apex itself, negate the off-apex representation and then replace each
of its now oppositely signed columns by a fresh negative-apex
representation. All secondary apices are in the same coordinate
cube, so the same construction works. This uses at most `L²` actual
flips, all outside the previous forbidden set and distinct by adding
each completed set of flip rows to the forbidden set. Intermediate
apices need not be reserved.

There are `2M³` completed representations, using at most `128K⁵`
reserved rows together, denoted by `R`. Our assumption on `f` ensures
`2^q(128K^5+1)≤2^{f−2}` for every stage. If a residual has
`|Δ_S|≤M` then every `|b_T|≤M²`, so choices among the fixed copies repair
it exactly.

**A smaller reserve with independently prescribed labels.** When
the reserve starts with labels of our choosing, every stencil requires
one cancellation identity. Choose the sign phase on that stencil
so its off-apex flip signs represent the desired signed anchor. Assign
initial bit zero to a plus sign and one to a minus sign. The actual
rows of distinct stencils are disjoint, so the assignments agree.
For each anchor `T`, use only `M·#{S in D:S⊇T}` copies for each sign,
the bound given directly by the formula for `b_T`. The number of
stencils over all anchors and signs is at most
`2 M sum_{S in D} 2^|S|≤2 M² 2^d`.

For long local coordinate cubes one can use stencils of length
`2^{d+1}−1`. Partition `f` free coordinates into `d+1` groups of
size at least `g=floor(f/(d+1))`. In each group choose an independent
uniform nonempty subset and toggle all its bits together. The
resulting `d+1` selector bits parametrize distinct inputs in the
coordinate cube. Each original coordinate depends on at most one
selector. Every order-`d` moment therefore ignores at least one
selector, giving cancellation by pairing on that selector with
the alternating signs of the `d+1`-cube. For a non-apex row, the
probability of a given original address is at most `1/(2^g−1)`.
Indeed the row determines the chosen subset in any selected group.
Thus a forbidden set `B` can be avoided whenever
`(2^{d+1}−1)|B|<2^g−1`, by the union bound. If this holds up to
`|B|=4 M² 4^d`, a reserve with at most `4 M² 4^d` rows suffices.
This applies to the full-block family below. The affine stencils
above allow shorter local coordinate cubes at the cost of a larger
reserve.

### Uniform leverage of the restricted feature space

Let `P` denote the real order-`d` feature space restricted to `Z`,
with the uniform probability measure, and let `Φ:Z→R^M` be any
orthonormal basis expressed as a row vector. Its pointwise leverage is

$$
L_Z=\max_{x\in Z}\|\Phi(x)\|_2^2
   =\sup_{p\in P\setminus\{0\}}\frac{\|p\|_\infty^2}{\|p\|_{L^2(Z)}^2}.
$$

At each `T in D` use its coordinate cube `2^U`. By Walsh orthogonality
and Cauchy–Schwarz on that cube, a degree-`d` polynomial satisfies

$$
|p(1_T)|^2\le K\|p\|^2_{L^2(2^U)}
\le \frac{K|Z|}{2^f}\|p\|^2_{L^2(Z)}.
$$

In the unique expansion `p=sum_{S in D}c_S m_S`, the same Boolean
interval inversion gives `c_S = sum_{T⊆S}(-1)^{|S\T|}p(1_T)`. Thus
`|c_S|≤2^d max_{T in D}|p(1_T)|`, and every row is the sum of at
most `M` such coefficients. Consequently

$$
L_Z\le\frac{K^3 4^d |Z|}{2^f}.
$$

### Freeze, round, repair

The following argument works with any valid upper bound for `L_Z`
and any fixed labels `π` assigned to the reserve.
It requires `ε≥4L_Z|R|/|Z|` and `0<ε≤1/2`.
Write `ρ=L_Z|R|/|Z|`, and put

$$
G=|Z|^{-1}\sum_{x\in Z\setminus R}\Phi(x)\Phi(x)^T,
\qquad
u=|Z|^{-1}\sum_{x\in R}\Phi(x)(y(x)-\pi(x)).
$$

Here `||G−I||≤ρ`. After freezing `R` to `π`, add
`Φ(x)^T G^{-1}u` for `x in Z\R`. This preserves the moments. Its
absolute magnitude at any point is at most `ρ/(1−ρ)≤ε/2`, so the new
table respects `[0,1]`. Positivity of `G` also means that the unfrozen
columns span `R^M`. Using the displayed bound on `L_Z` and
`|R|≤128K⁵` gives the stated sufficient condition on `ε`.

Maximize a linear program over the unfrozen rows with these equalities
and box constraints `0≤p_x≤1`. If `j(x)` is the `n`-bit integer
index of `x`, take objective weights `B^{j(x)}` for an integer
`B>(M+1)M!`. At an optimal dual vector `λ`, the complementary-slackness
rule off ties sets the row according to the sign of
`B^{j(x)}−λ·m(x)`. One can choose an optimal `λ` with `M` independent
tie vectors. In fact if the existing ties do not span, move along a
nonzero direction perpendicular to all their columns. The piecewise
linear dual objective is locally affine with zero slope in both
directions. Column rank ensures a new tie occurs in one direction
after finite displacement. Stopping at the first new tie preserves
the value and increases the rank.

Given these `M` tie addresses, Cramer's rule expresses the reduced
cost at a non-tie row as a sum over `M+1` distinct powers of `B` with
integer coefficients after multiplying by a nonzero determinant.
Every coefficient has absolute value at most `M!`, by the determinant
bound on `0/1` matrices. The largest exponent with nonzero coefficient
determines the sign of the numerator, since the smaller terms sum to
strictly less than one unit of that power. Thus there are no other
ties. A circuit finds the sign using fixed tie addresses, polynomially
many fixed `O(M log M)`-bit integer coefficients, degree-`d` monomials,
and comparisons of `n`-bit indices. It never evaluates a power of `B`.

Set the tie rows to zero and retain the prescribed labels on the reserve. Integral
`μ` implies an integral residual, and using at most `M` fractional
ties implies `|Δ_S|≤M`. The preallocated matching flips repair it
exactly. Address tests for the reserve and chosen flips cost
`O(nK⁵)` gates. All data that must be hardwired therefore have
polynomial size in `n,K`.

## Count of full blocks

Let `B₁,...,B_r` be disjoint blocks each of size `d`, with remaining
bits unconstrained, and consider

$$
p(x)=\sum_{i=1}^r\prod_{j\in B_i}x_j,
\qquad Z=p^{-1}(0).
$$

Then `Z` is the product of punctured block cubes and the unconstrained
bits. It is a downset with a coordinate cube of dimension `f=n−r`
through every anchor: in each block pin one of the zeros of the
anchor to zero. A single such cube may have density exponentially
small in `Z`, yet the reserve does not require one common cube.
Membership in `Z` costs `O(n)` gates. Its density is
`(1−2^{-d})^r ≥ 1−r2^{-d}`. In particular if `d=ceil(log₂ n)` the
density approaches `1` and `f=n−O(n/log n)`.

There is a stronger leverage estimate for this domain. For each
punctured block, choose an orthonormal basis for the uniform measure
adapted to the filtration by local polynomial degree, with constant
vector `1` of degree zero. Do the same for each remaining bit, treated
as its own factor. Each nonconstant local basis function has
supremum at most the square root of the alphabet size, at most
`2^{d/2}`. Products with summed local degree at most `d` are an
orthonormal basis of the restricted global degree-`d` space. To see
both inclusions, expand each degree-`d` monomial within the local
degree filtration, and conversely multiply low-degree representatives
of the basis functions. Each such product has at most `d` nonconstant
factors, so its squared supremum is at most `2^{d²}`. Hence

$$
L_Z\le K 2^{d^2},\qquad
\epsilon\ge \frac{512K^6 2^{d^2}}{|Z|}
$$

is sufficient for the same exact circuit theorem. At logarithmic
order this threshold is `2^{-n+O(log² n)}`. In particular
`ε=2^{-ceil(n/8)}` suffices for all large `n`. This addresses the
relative-interior step on this zero set even when querying a variable
in every full block is too costly as a recursive operation.

The shorter stencils with independently prescribed starting phase
improve the displayed sufficient slack to
`16 K³ 4^d 2^{d²}/|Z|` on this family.

The local construction also gives signed repairs relative to its own
parity reserve: if `max_S|Δ_S|≤2^{3n/4}`, the sum of the absolute
Möbius coefficients is at most `K 2^d 2^{3n/4}`. Building that many
fresh signed units uses at most `2^{3n/4+O(log² n)}` actual flips,
since each unit costs at most `(8K)^2`. The disjointness condition
holds with `f=n−O(n/log n)`, even if any prescribed `2^{3n/4}`
addresses must already be avoided. This establishes the repair on a
designed reserve and permits the fractional circuit construction
above. The repair question in Desk draft `cd089eb69ce8` asks for
flip directions fixed by an arbitrary original Boolean word `b₀`.
Its hypotheses do not give a parity reserve on usable rows.

## No-separator profiles with much smaller relative slack

The following example applies to any downset in which every anchor
of weight at most `d` extends to an element of weight `d+1`. Put

$$
z(x)=\begin{cases}
0,& |x|\le d+1\text{ and } |x|\equiv d\pmod 2,\\
1,& \text{otherwise}.
\end{cases}
$$

There is no nonzero weak separator in the restricted degree-`d`
feature space, meaning no restricted polynomial `q` other than the
zero function has `(2z−1)q≥0` everywhere on `Z`. For each anchor
choose an extension `U` of weight `d+1`. On `2^U` the function
`2z−1` is the full parity up to sign, and its correlation with `q`
is zero by degree. The separator property gives all terms one sign,
so `q` vanishes on the entire cube, including that anchor. Downset
interpolation now gives `q=0` on all of `Z`. Equivalently, the profile
is in the relative
interior of the moment zonotope. The equivalence follows by a
supporting functional, since a Boolean profile maximizes it exactly
when its signed column values all have the required sign.

For every viable `d`-set `S`, the points `x⊇S` with `z(x)=0`
consist of the single point `S`. Thus for any witness
`y:Z->[ε,1−ε]` with the same profile,

$$
\epsilon\,|\{x\in Z:S\subseteq x\}|
\le \sum_{x\in Z} m_S(x)(1-y(x))
= \sum_{x\in Z} m_S(x)(1-z(x))=1 .
$$

On the full-block family with at least `d` blocks, choose one
coordinate in each of `d` distinct blocks. Under the uniform measure
on `Z`, the probability of containing `S` is
`((2^{d−1}−1)/(2^d−1))^d=2^{-d}(1−o(1))` when `d=ceil(log₂ n)`.
Hence `ε≤(1+o(1))2^d/|Z|` even on a valid zero set of density
`1−O(1/log n)`. The example itself has an `O(n log n)`-gate circuit
using a binary population count and bounded integer comparisons.
It shows the gap between qualitative relative interior and the
quantitative slack used by the reserve construction on a family
with strong local coordinate cubes.

## A small exceptional part of an arbitrary downset

For an arbitrary downset `Z`, let `Z_good` be the union of its
coordinate cubes with dimension at least `f`. Then `Z_good` is a
downset satisfying the anchor condition, and every element in
`Z\Z_good` has weight less than `f`. For `f/n≤a<1/2` this exceptional
set has size at most `2^{H₂(a)n}`, where `H₂` is binary entropy.
One can hardwire any chosen Boolean values there, subtract their
moments, and apply the theorem to the remaining profile if it has
the required quantitative witness on `Z_good`. With a circuit for
membership in `Z`, this costs at most `O(n 2^{H₂(a)n})+poly(n,K)`
additional gates. The guarantee that the reduced profile admits the
quantitative witness remains a separate hypothesis.

The [Lean file](DownsetMomentLattice.lean) checks the integral
Boolean-interval inversion for every finite downset.
The circuit size and slack estimates are proved above.
