# Rigid rare fibers with strictly interior moments

For a Boolean word on the cube, its order-`d` moments are
`sum_{x⊇S} b(x)` for all `|S|≤d`. A word is rigid here if those
moments determine it among all Boolean words. A relative interior
witness is a real word with the same moments whose values lie in
`[β,1−β]` for some positive `β`.

## A rigid family on arbitrarily large coordinate cubes

For every `m≥5`, on the `m`-bit cube put `b(x)=0` at Hamming weights
one and four, and `b(x)=1` elsewhere. Its order-three moments
determine it among all Boolean words. They also admit a pointwise
fractional witness at slack at least `2^{-m}/(24m⁸)`.

To prove rigidity, consider any proposed same-profile Boolean change.
The plus flips occur at weights one and four. Let `P₄` count the
plus flips at weight four and `C_j` count the minus flips at weight
`j`. The order-three score at weight `k`

$$
q(k)=(k-1)(k-3)(k-4)
$$

vanishes at the plus weights and at weight three. Its values at
weights zero, two and five are `−12`, `2` and `8`. At all weights
at least six its value is at least `30`. Score equality yields

$$
12 C_0=2C_2+8C_5+\sum_{k\ge6}q(k)C_k.
$$

Since `C₀≤1`, there are no flips at weights at least six and
`C₅≤1`. If `C₅=0`, summing moment equalities over pairs and over
triples gives `6P₄=C₂+3C₃` and `4P₄=C₃`. These force
`P₄=C₂=C₃=0`. The score equality then gives `C₀=0`, and the
constant moment forces no plus flips at weight one either.

Suppose instead `C₅=1`, and let `Q` be the single changed five-set.
The score gives `C₀=1` and `C₂=2`. The pair and triple sums give

$$
6P_4=2+3C_3+10,\qquad 4P_4=C_3+10,
$$

so `P₄=3`. Fix any pair `T` with `T⊈Q`. Let `P₄(T)` count
the changed four-sets and `C_i(T)` count the changed `i`-sets
containing `T`. Equality at `T` and summation over triples
containing `T` give

$$
P_4(T)=C_2(T)+C_3(T),\qquad 2P_4(T)=C_3(T).
$$

Thus every changed four-set is contained in `Q`. Exactly three of
the five four-subsets of `Q` have been changed. The other two
omit distinct vertices `a,b`. The triple `Q\{a,b}` is contained
only in those two four-subsets, so the minus flip at `Q` cannot
be balanced on its triple moment. This contradiction proves
rigidity.

For positive real slack, let `χ(x)=(-1)^|x|`. For each five-set
`Q`, extend `χ(x)(2|x|−5)` on `2^Q` by zero outside that cube.
It kills all order-three moments because on five free bits its
Walsh frequencies have degree four. Sum these functions over all
`Q`, obtaining `G`. On each row of weight at most five, all its
nonzero terms have the allowed sign `1−2b(x)` and absolute value
at least one. Also `||G||_∞≤5m⁵`. Its other entries are zero.

For each `Y` of weight at least six, let `k_Y` have entry `−1` at
`Y` and the order-three Möbius expansion of `m(Y)` at the
weight-at-most-three anchors. This again kills all order-three
moments. Its anchor coefficients are

$$
c_{T,Y}=1_{T\subseteq Y}(-1)^{3-|T|}\binom{|Y|-|T|-1}{3-|T|}
$$

for `|T|≤3`, by the alternating partial binomial sum. Their
absolute values are at most `m³`. Set

$$
g=G+\frac{1}{2^{m+1}m^3}\sum_{|Y|\ge6} k_Y.
$$

The perturbation changes any anchor by at most `1/2`, so every
low-weight row keeps the allowed sign and absolute value at
least `1/2`. Each high-weight row is negative with absolute
value `1/(2^{m+1}m³)`, as prescribed by the starting word there.
Since `||g||_∞≤6m⁵`, the fractional word `b+g/(12m⁵)` keeps all
order-three moments and gives the asserted slack.

## Lifting the order and embedding as a graph fiber

Let `r≥0`, add `r` auxiliary bits `z`, and complement `b` on the
odd-parity auxiliary assignments. On the `m+r`-bit cube the
result is rigid at order `d=3+r`. Indeed equality of moments up
to this order implies equality of order-three moments on each
auxiliary slice. The indicator of a specified auxiliary slice
has degree `r`, so multiplying it by any degree-three monomial
uses only order `d`. Apply the rigidity of `b` or its complement
on every slice.

Complement the fractional witness on the same auxiliary
assignments. The difference between the fractional and Boolean
words factors as a base null vector times full auxiliary parity.
A test monomial of base degree at most three is killed on the
base cube. For base degree greater than three it has auxiliary
degree less than `r`, so it is killed by auxiliary parity. The
slack is the same as on the base cube.

In a star graph, the independent sets with the center present
form a coordinate cube on the isolated vertices. For ambient
order `D=ceil(log₂ n)`, take `r=D−4` in that cube to obtain
rigidity at its conditional order `D−1`. If its dimension is at
most `(1/8−η)n` for fixed `η>0`, it has the Desk fractional
slack `β=2^{-ceil(n/8)}` with room to spare. Every exact target
with unchanged moments involving the center must leave that
fiber's Boolean labels fixed. Interior fractional motion there
is possible in every row despite this rigidity.

The two properties can hold simultaneously for a complete Desk
instance with a reachable nonzero shift. On the center-absent
cube of dimension `n−1`, use full parity as the baseline and
the constant half-valued word as its interior witness. Replace
the center-present baseline by the fractional word above. This
keeps all moments involving the center. The other moment changes
can be canceled on the full center-absent cube using its
degree-`D` Walsh reproducing kernel. Explicitly, a row value
change of magnitude at most one on the small cube produces on
the large cube a correction of supremum at most
`K·2^{m+r}/2^{n-1}`, where `K=∑_{j≤D} binom(n,j)`. This follows
by expanding the reproducing kernel for one point, then summing
the changes. The bound tends to zero. Finally flip the origin
of the large cube to define the Boolean target. The additional
supremum `K/2^{n-1}` is at most `εβ` for large `n`, supplying the
gauge. It also fits in the interior witness on the large cube.

This instance has a one-row repair. It shows why a proof for all
downsets cannot treat continuous interior mobility of rare
fibers as an integer reserve, even for independent-set domains
of a single star. A global method can instead account for such
a fiber by pinning it, provided the rest of the moment system
can absorb the resulting high-order spill.

## Rank-one downset kernels

The rank-one obstruction in
[Half-lattice moment repair](https://github.com/Fabnil/pequalnp-proofs/blob/b5bd6d86276283339bc7e1d1336b401710d696aa/research/half-lattice-moment-repair.md)
cannot occur on a downset. For degree `d` the viable rows of
weight at most `d` are an integral basis of the moment lattice
by Möbius inversion. The rank of the integer kernel is the
number of rows of weight greater than `d`. If it is one, its
only high row `U` has weight exactly `d+1` by downward closure.
The primitive kernel is full parity on `2^U`, extended by zero,
up to sign. Its maximum absolute coordinate is `1` and its
ℓ¹ norm is `2^{d+1}`. This leaves possible higher-rank oriented
integer obstructions, as the rigid family itself illustrates.
