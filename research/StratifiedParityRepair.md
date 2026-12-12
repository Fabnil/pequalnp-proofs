# Stratified exact repair for bounded-cover independent sets

Let `Z` consist of all independent sets of an `n`-vertex graph.
Let `d=ceil(log₂ n)`, `K=∑_{j≤d} binom(n,j)`, and let `A_Z`
have an AND moment coordinate for every subset of at most `d`
vertices. Write `β=2^{-ceil(n/8)}`, `ε=2^{-ceil(n/4)}`.

**Theorem.** Fix a bound `c₀` on the size of a vertex cover.
There are constants `C,n₀` depending only on `c₀` such that,
for every `n≥n₀`, every `n`-vertex graph with a vertex cover
of size at most `c₀`, either parity phase of the full `n`-bit
input as a baseline `b₀:Z→{0,1}`, and every integral vector

$$
\Delta\in\epsilon\beta A_Z[-1,1]^Z,
$$

there is a Boolean word with profile `A_Zb₀+Δ` that differs
from `b₀` in at most `2^{5n/8+C log² n}` rows. The conclusion
is exact Boolean reachability and a repair bound. No Boolean
target witness or target interior witness is needed in the
hypotheses. In particular this covers any number bounded by
`c₀` of disjoint stars, with arbitrary leaf counts.

The same result holds for any baseline whose restriction to
each retained chart below has a `[1/4,3/4]` representative for
its local order-`d` moments. This is a starting-profile
condition and supplies the neutral motion used by the proof.

## Stratification and integration

Let `C₀` be a chosen vertex cover of size `c≤c₀` and let
`L` be the remaining independent vertex set. A fixed
independent head pattern `T⊆C₀` leaves the free tail
coordinates `F_T=L\N(T)`. Its chart is a cube of dimension
`f_T=|F_T|`. The dimensions are nonincreasing under inclusion
of head patterns.

Choose `f_* = floor(3n/8 − C₁ log² n)` for a fixed positive
`C₁`, for example `C₁=10`. Keep the charts with `f_T≥f_*` as
`G` and call the other rows `B`. Both the original domain and
the retained part are downsets. Any subset of a retained row
has a smaller head pattern and hence a retained chart. The
empty-head chart is retained for sufficiently large `n`.
Also `|B|≤2^{c+f_*}`. Every retained anchor `S` of order at
most `d` has a cone of size at least `2^{f_*-d}`, by taking
its own head chart and varying the unprescribed free bits.

Choose `u:Z→R` with `A_Zu=Δ` and `||u||∞≤εβ`. If a
physical moment coordinate is absent from `G`, its shift has
absolute value at most `εβ |B|<1`. That shift is an integer,
so it is zero. Thus the requested shift belongs to the full
integer lattice of viable coordinates on `G`.

Transfer `w=A_Bu|_B` into the retained part. In each viable
coordinate `|w_S|≤εβ |B|`; in nonviable coordinates `w=0`.
Using the independent AND coordinates of a downset and the
disjoint unit representations of the upper-cone construction,
this gives `h:G→R` with

$$
A_Gh=w,\qquad
\|h\|_\infty\le \epsilon\beta\,2^{O(\log^2 n)}.
$$

Indeed each unit has `R≥2^{f_*-O(log² n)}` internally disjoint
representations with coefficient norm `L'=2^{O(log² n)}`.
Spread each `w_S` evenly among them and sum over at most `K`
units. The result uses `|B|/R≤2^{c+O(log² n)}`. This step
only needs the gauge and integrality. [Integer units and the signed local limit theorem](https://github.com/Fabnil/pequalnp-proofs/blob/b5bd6d86276283339bc7e1d1336b401710d696aa/research/SignedMomentRepair.md).

On a retained chart, the starting parity is the parity of
all its `f_T>d` free bits, up to a phase. Its local order-`d`
profile therefore equals that of the constant half-valued
word. For the more general baseline, use the hypothesized
local representative in each chart. The combined fractional
word `v:G→[1/4,3/4]` has the same moments as `b₀|_G`, since
every ambient moment restricts in a chart to either zero or
a monomial of degree at most `d` in the free coordinates.

Take `a=2^{-3n/8+C₂ log² n}` with a sufficiently large fixed
`C₂`. The fractional change on `G` is

$$
a(v-b_0|_G)+u|_G+h.
$$

Its image is exactly `Δ`. The norm of `u|_G+h` is at most
`a/8` for all large `n`, by taking `C₂` larger than the
constants above. Thus the allowed genuine flip probability on
each row of `G` lies in `[a/8,a]`; on `B` the flip probability
is zero. The expected shift in the viable moment coordinates
is integral. The local limit estimate applies on `G` since
`a R≥2^{C₂ log² n−C₁ log² n−O(log² n)}`. The required
dimension, coefficient, and lattice factors are all bounded
above by fixed `2^{O(log² n)}` terms. The probability of the
exact shift is at least `exp(−2^{O(log² n)})`. The probability
of over `4aN` flips is smaller by the Bernoulli count bound.
This gives the claimed repair, with every row of `B` left
at its starting value.

## Arbitrary starting labels when removing a head group frees a large block

The following positive class uses the original hypotheses of
the Desk draft, including target reachability and its global
slack. It allows arbitrary baseline labels.

Let `Q⊆C₀` be a set of head vertices to remove from all
retained head patterns. Write `P(T)=T\Q`. Suppose for some
fixed `γ>1/8` that every retained head chart has at least
`γn` free tail bits, and that every removed head chart obeys
`f_{P(T)}−f_T≥γn`. Then the weighted rare-cone theorem gives
the Desk cap. It gives `O(2^{(1−λ)n})` flips for every fixed
`0≤λ≤1/4` with `λ<γ−1/8`.

For a viable anchor, project every removed row containing it
to the corresponding retained head `P(T)`, and expand in all
tail positions newly available there. This preserves the
anchor because none of its head bits are in `Q`, and its tail
bits are already available in the old head chart. If the
retained cone size is `H_S` and the number of removed rows
in that cone is `B_S`, this counting gives

$$
H_S\ge 2^{\gamma n-d},\qquad
B_S/H_S\le 2^{|Q|-\gamma n}.
$$

For the ratio, each retained head has at most `2^{|Q|}`
removed head preimages, and every expanded old chart has
at least `2^{γn}` times its previous number of rows containing
the tail anchor. The conditions of the weighted theorem now
follow. [Weighted correction theorem](https://github.com/Fabnil/pequalnp-proofs/blob/e0be60d53/research/WeightedRareCones.md).

An independent false-twin class of at least `γn` vertices,
with neighbor set `Q`, supplies such a block. Removing `Q`
from the selected head bits makes the whole class free. It
was entirely pinned to zero on every removed chart. This
also works for a disjoint-star graph as soon as a single
star has more than `(1/8+η)n` leaves for fixed `η>0`, with
arbitrary scales for all other stars. Dense independent-set
domains have bounded vertex cover because a matching of
size `q` gives density at most `(3/4)^q`, and the endpoints
of a maximal matching cover all edges. The full arbitrary
baseline case is still open when the disjoint stars all
have fewer than this many leaves.
