# Sharp ternary width on the ordered-pair incidence cut

Let the branch vertices have colors in a finite alphabet of size $q$.
For every ordered pair of branch vertices, introduce a pair color
which must differ from both endpoint colors. Divide the branch
vertices into left and right sets $L,R$ by a Boolean mask.
Independently, a second mask sends each ordered pair color to
the left or right side. A left assignment induces its relation
of permissible right assignments. Assume these relations can
all be recorded using $k$ covers up to a simultaneous renaming
of the right colors. Precisely, every realizable left assignment
admits a cover label and a permutation so that its residual
is that cover composed with the permutation.

If $L$ and $R$ each contain $m$ vertices, then for $q=3$

$$
3^m\le 6k.
$$

This strengthens the factor $2^m$ in
[the additive-mask Desk card](https://opengoat.com/c/pnp/t/304a138fff272dab30c316b2700ca5d5659a89832d540f3ada20015adc06e635.json).
The [Lean file](OrderedPairTernaryFloor.lean) proves the new
bound from the exact mask hypotheses. It also verifies
$q^m \le q! k$ for $3\le q\le5$ in the sampled cut.
The larger-alphabet refinement below is proved in text.

## The residual construction

Pick distinct vertices $u_1,\ldots,u_m$ on the left and
$v_1,\ldots,v_m$ on the right. For each ternary word
$a=(a_1,\ldots,a_m)$, color both $u_i$ and $v_i$ by $a_i$.
Fix any colors on the other branch vertices. Give the
ordered pair $(u_i,v_i)$ color $a_i+1\bmod3$.
Give every other ordered pair any color different from
its endpoints. There is always at least one such color.
This is a full feasible assignment. Split it using the
two masks to obtain a realizable prefix and its own
right witness.

Consider different words $a,b$, and choose a position
$i$ at which they differ. Exactly one of $a_i+1=b_i$
and $b_i+1=a_i$ holds modulo three. Suppose the first
holds. If $(u_i,v_i)$ belongs on the left, the prefix for
$a$ is incompatible with the right witness for $b$:
the pair color from $a$ equals the right endpoint color
from $b$. If the pair belongs on the right, the prefix
for $b$ is incompatible with the right witness for $a$:
the pair color from $a$ equals the left endpoint color
from $b$. The second modular equality is handled by
interchanging the words. One incompatible crossing
suffices to distinguish the two right residuals,
since both original full assignments are feasible.

Thus there are $3^m$ distinct residuals before identifying
colors. Two different residuals cannot have the same
ordered pair of cover label and permutation. There are
at most $6k$ such ordered pairs. The argument allows the
pair mask to vary arbitrarily among nodes of a partition
tree.

For the exact additive-mask model, put $w(t)$ equal to
the number of left branch bits at node $t$. Starting at
weight $3m$ with $m>0$, whenever the current weight exceeds
$2m$, an additive split has a child of weight at least
$m$. That child has smaller height. A node of weight
between $m$ and $2m$ is therefore reached. Its mask
supplies the required samples from each side. This
step does not require disjointness among all node masks:
the additivity and descent hypotheses suffice.

## Two orientations and more colors

The generic Lean construction accepts two selectors
$g_+,g_-$ on the digit alphabet, both avoiding the
digit's own color. Use $g_+$ to color $(u_i,v_i)$ and
$g_-$ to color $(v_i,u_i)$. If for any distinct digits
$x,y$ some selector sends either $x$ to $y$ or $y$ to
$x$, the same argument applies. It does not matter
whether the two oriented pairs have the same mask bit.
For $q=3,4,5$, the cyclic shifts by one and two cover
every unordered pair and give $q^m\le q!k$.
For every $q\ge5$, retaining five digits in the selector
argument gives $5^m\le q!k$. With one ordered test per
position there are at most $q$ covered unordered pairs,
so this selector method covers all pairs only for
$q\le3$. With two tests it covers at most $2q$,
which suffices only up to $q=5$.

For arbitrary $q\ge4$, a different use of the pair mask
gives the stronger asymptotic lower bound
$q^{\min(|L|,|R|)-O(q+\log(2|R|))}\le q!k$.
Suppose $R$ is nonempty and let
$D=16(q+\lceil\log(2|R|)\rceil)$.
Use only the orientation $(u,v)$ with $u\in L$ and
$v\in R$ when counting crossing pairs.

If some $v$ has fewer than $D$ crossing pairs assigned
left, it has at least $|L|-D$ left endpoints with the
pair $(u,v)$ assigned right. Vary all their branch colors
independently. For each row choose left pair colors so
that every right branch vertex may use either of two
fixed colors $H=\{h_0,h_1\}$. On every left-assigned pair
with a right endpoint choose its color outside $H$ and
outside the used left endpoint color, if any. This is
possible for $q\ge4$. On pairs wholly on the left
choose any valid color. If two chosen left colorings
differ at a vertex $u$, exhibit a right witness for the
first using a color from $H$ at $v$ different from
the second coloring's color at $u$. Give the right pair
$(u,v)$ the latter color. This witness is valid for
the first row and invalid for the second. Complete every
other right pair independently by choosing a color
different from its endpoints.

If each $v$ has at least $D$ crossing pairs assigned left,
choose a fixed two-color left coloring in which every
$v$ sees at least $q$ neighbors of each fixed color
along such pairs. An independent fair two-coloring
has this property with positive probability. For each
$v$, among any $D$ distinct neighbors the probability
of fewer than $q$ of either color is at most
$2e^{-D/8}$ by the bounded independent-sum tail estimate,
and the union over $R$ is less than one. For each target
right branch coloring $d$, and for each $v$, use
$q-1$ distinct such neighbors to assign $q-1$ left
pair colors, one for each color different from $d(v)$.
The neighbor for an excluded color must itself have a
different color, which the fixed coloring guarantees.
The pair choices for different $v$ use different
ordered pairs. Complete remaining pairs compatibly
with the chosen $d$. The constructed prefix now
forces $d(v)$ at every $v$, so different target
colorings induce distinct residuals. This case gives
$q^{|R|}$ raw residuals and the previous case gives
at least $q^{\max(0,|L|-D)}$.

## Sharpness in the ternary case

At a cut with $|L|=m$ and every ordered pair assigned
right, the residual depends only on the left branch
coloring. Distinct left colorings induce distinct
residuals for $q\ge3$: use one right vertex with a color
different from the two disputed left colors and use the
second disputed color at the corresponding right pair.
Permuting a residual is exactly the same as permuting
its left coloring. For $q=3$ and $m>0$ the number of
orbits is $(3^m+3)/6$. In the orbit count the identity
fixes $3^m$ colorings, the three transpositions each fix
one, and the two 3-cycles fix none. Since $3^m$ is
$3$ modulo $6$, the lower bound on the integer $k$
equals this sharp value.

This width floor applies to the specified residual
equivalence under a partition and color renaming.
It does not give a lower bound for unrestricted
Boolean circuits without an additional reduction to
that representation.
