# Exact repair using local rare-cone bounds

Let `Z` be a downset on `n` bits, `N=2^n`, `d=ceil(log₂ n)`,
`K=∑_{j≤d} binom(n,j)`, and let `A_Z` be its order-`d` AND moment
matrix. For the [Desk repair draft](https://opengoat.com/c/pnp/t/cd089eb69ce844671873c936f99568610e06f3170a34cbf37228372bd26fc16a.json)
write `β=2^{-ceil(n/8)}`, `ε=2^{-ceil(n/4)}`. Assume a Boolean
starting table `b₀`, a target `b` with both Boolean and `[β,1−β]`
representatives, and `b−A_Zb₀∈εβ A_Z[-1,1]^Z`.

Choose a nonempty downset `G⊆Z` and set `B=Z\G`. For each viable
anchor `S∈G` of weight at most `d` put

$$
H_S=|\{x\in G:S\subseteq x\}|,\qquad
B_S=|\{x\in B:S\subseteq x\}|.
$$

Fix `0≤λ≤1/4` and `η>0`. If for all these anchors

$$
H_S\ge 2^{(1/8+\lambda+\eta)n},\qquad
\frac{B_S}{H_S}\le 2^{-(1/8+\lambda+\eta)n},
$$

then there is an exact repair with `O(2^{(1−λ)n})` true flips.
For `λ=0` it can meet the absolute `floor(N/4096)` cap. The
needed exponent margin can be only `C log² n` for a large
absolute `C`. The entire removed set may be large compared
with some retained upper cones. The bound applies to the
number of removed rows meeting each individual cone.

## Correction after pinning

Choose a Boolean target witness `b₁` and pin the rows in `B` to
their values in `b₁`. For the fractional mixture on `Z`, take
`b'=(1−a)b₀+a v+(1−a)u`, where `A_Zv=b`, `v∈[β,1−β]^Z`,
`A_Zu=b−A_Zb₀`, and `||u||∞≤εβ`. Choose `a≥2ε` of order
`2^{-λ n}` and at most `2^{-16}` for sufficiently large `n`.
Thus each original fractional flip probability lies in
`[aβ/2,a]` and `A_Zb'=b`.

The physical moment adjustment on `G` is

$$
w=A_B(b'|_B-b_1|_B)=A_G(b_1|_G-b'|_G).
$$

It lies in the real column span of `G`. In particular its
nonviable coordinates are zero. In each viable coordinate,
`|w_S|≤B_S`, since the only removed columns contributing there
are those containing `S`.

For a given `S`, the integer moment unit `e_S` has
`R_S=floor((H_S−1)/(2^dK²))` pairwise disjoint representations
in `G` with norm at most `L=4^dK`. To recall the construction,
write `e_S` by Möbius inversion as a signed sum of at most
`2^d` anchor columns for subsets of `S`. For any `Y⊇S` in `G`,
each such anchor is interpolated on its interval with `Y` from
the rows obtained by at most `d` deletions of `Y`. This costs
at most `K` rows and coefficient norm at most `2^dK`. A used
row excludes at most `K` choices of `Y`, so the representations
can be kept disjoint. [The integer construction and local limit estimate](https://github.com/Fabnil/pequalnp-proofs/blob/b5bd6d86276283339bc7e1d1336b401710d696aa/research/SignedMomentRepair.md).

Spread the coordinate `w_S` evenly across its `R_S`
representations. Their disjointness gives a correction of
supremum at most `L B_S/R_S` for this unit. Summing over the
at most `K` independent AND coordinates gives a vector `h`
on `G` with

$$
A_Gh=w,\qquad \|h\|_\infty\le L\sum_S B_S/R_S=o(a\beta).
$$

Add `h` to `b'|_G`. All allowed flip probabilities are still in
`[aβ/4,2a]` for large `n`. Their expected physical moments equal
those of `b₁|_G`. Viable AND coordinates are integral lattice
coordinates on a downset, and the corrected target in those
coordinates is integral. The local limit criterion applies
with `min R_S` because `aβ min R_S` exceeds every fixed required
quasipolynomial factor. The Bernoulli count tail then gives an
exact core repair with at most `8aN` flips. At the empty anchor
the local ratio bounds `|B|=o(aN)`, which also pays for all
pins. For `λ=0`, taking `a=2^{-16}` fits the cap.

If every nonviable core coordinate has shift zero, one can pin
the removed part to `b₀` itself. A sufficient condition is
`εβ |Z∩↑S|<1` for each such coordinate, since its requested
shift is integral. The adjustment `[A_B(b'|_B−b₀|_B)]_S` then
has size at most `a B_S`, and the target core shift is integral
in the full viable lattice. Thus in this variant the ratio
condition only needs `B_S/H_S≤2^{-(1/8+η)n}` for every `λ`.
The minimum cone condition still uses the chosen `λ`.

## Split graphs

Suppose the graph has a clique `C` and an independent set `L`
partitioning its vertices. Its independent-set domain `Z`
is the zero set of the nonnegative degree-two polynomial
`sum_{ij in E} x_i x_j`. Let `c=|C|` and `f₀=|L|=n−c`.
Independent sets with no chosen clique vertex form a complete
tail cube of dimension `f₀`. For each `i∈C`, the independent
sets with exactly `i` in the clique correspond to a cube of
dimension `f_i=|L\N(i)|`. These are all the strata.

For density greater than `2^{-12}`, the estimate
`|Z|≤(c+1)2^{n-c}` forces `c≤16`, since `(c+1)2^{-c}`
strictly decreases for `c≥1` and is below `2^{-12}` at `c=17`.
Remove all singleton-clique strata with `f_i≤n/2`. Their union
is the removed part `B`, and the retained part is a downset.
If a viable anchor contains a clique vertex, it is a retained
one, and no removed row contains it. Its retained cone has at
least `2^{f_i-d}>2^{n/2-d}` rows. Any anchor containing only
tail vertices has retained cone at least `2^{n-c-d}` from the
empty-clique cube, while all removed rows together number at
most `c2^{n/2}`. The weighted theorem with `λ=1/4` gives a
repair using `O(εN)=O(2^{3n/4})` flips. In particular it meets
the Desk cap. When density is at most `2^{-12}`, reachability
alone meets that cap.

One can also state a uniform bound `2^{3n/4+O(log² n)}` without
a density restriction. If `c≥n/4−C log² n`, the cardinality
bound gives that many total rows already. Otherwise switch
the removal cutoff to `f₀/2`. Every retained clique cone has
size at least `2^{f₀/2-d}`, and an empty-clique anchor sees
removed-to-retained ratio at most `c2^{-f₀/2+d}`. The gap
`f₀/2−3n/8>(C/2) log² n` pays for all the quasipolynomial
losses in the finite estimates for sufficiently large `C`.
Taking `a=2ε` then gives the stronger `O(εN)` in that case.

The same condition is available for any graph with a bounded
vertex cover. For a retained head pattern `S` in the cover,
only removed head patterns containing `S` can contribute to
its correction. A clique excludes nesting of nonempty head
patterns, which is why all its rare strata can be removed
independently of their sizes. A general vertex cover permits
nested rare strata, so the weighted bound alone leaves a
second question about finding a retained core.

## Nine stars obstruct the local-ratio criterion

Take nine disjoint stars with `s` leaves each and add
`u=floor(s/100)` isolated vertices. Then `n=9(s+1)+u`. For a
head anchor `T_j` of `j` fixed centers, the full cone size is

$$
|Z\cap\uparrow T_j|=2^u(2^s+1)^{9-j}.
$$

The independent-set density is `2^{-9}(1+2^{-s})^9`. As
`s` grows, the order-eight cone is smaller than `2^{n/8}` and
the ratio of two successive cone sizes is `(2^s+1)^{-1}`,
larger than `2^{-n/8}`. A downset core with minimum cone size
at least `2^{n/8}` therefore excludes `T₈`. If it excludes
`T_{j+1}`, all rows above that anchor belong to the removed
part. If it contains `T_j`, its removed-to-retained cone
ratio at that anchor is at least `(2^s+1)^{-1}`. Induction
forces it to exclude the empty anchor, contradicting a
nonempty core. This argument holds for every choice of core.

The exact draft hypotheses also hold on this family for some
nonzero shifts. Use the full input parity baseline. Every fixed
center pattern leaves at least `u>d` free isolated vertices,
so parity has central moments on the entire domain. The moment
change from flipping the origin lies in the required gauge
by the order-`d` Walsh reproducing kernel on the empty-center
cube of dimension `n−9`. Its supremum is at most `K2^{-(n-9)}`.
Adding this real change to the constant half-valued witness
gives the target interior slack. This target has a one-row
repair. The phenomenon concerns the proof criterion, whose
minimum-cone and contamination requirements cannot both hold
on this dense degree-two family.
