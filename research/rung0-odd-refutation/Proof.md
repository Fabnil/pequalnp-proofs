# Odd-order projective-plane counterexample to L-meta-17798

For $k\ge 6$, put $T=3^k$, $q=3^{8k}=T^8$, and $K=\mathbf F_q$.
There are fan-in-two monotone circuits for the projective plane over $K$ of
size $O(k^{10}q^{23/8})$ that accept every input containing an incident pair and
reject every input with at most $q$ active lines and no incident pair. For sufficiently
large $k$ they can be put in the exact wire-set normal form of L-meta-17798
with $100s<Nq$, where $N=q^2+q+1$ and $s$ is the number of gates.

The construction adapts ceyirelehe47's hashing and word representation. It uses
ternary coordinates for the field arithmetic and reuses one polynomial hash
family at every address-elimination step. [PR #50344](https://github.com/open-goat/pequalnp-proofs/pull/50344)

## Hash families

Let $w=8k$. Use a fixed $\mathbf F_3$-basis to encode a field element in
$\mathbf F_3^w$ and a pair in $\mathbf F_3^{2w}$. The families below are
fixed for each $k$. Their descriptions determine the circuit wiring.

**Perfect families.** For either word length $w$ or $2w$, use linear maps
into $\mathbf F_3^{2k+2}$, with $9T^2$ buckets. For a uniformly random
matrix, the images of two distinct words coincide with probability
$(9T^2)^{-1}$. In each row the dot product with their nonzero difference
is uniform, by varying a coefficient in one nonzero coordinate. For any set
of at most $T$ words, the probability of any collision is at most
$\binom{T}{2}/(9T^2)<1/2$. There are at most $Tq^{2T}$ nonempty sets of
these sizes in either domain. Taking
$\lceil\log_2(8Tq^{2T})\rceil=O(kT)$ independent matrices and applying the
union bound gives a family containing an injective map on every such set.
Use separate families for the line labels $K^2$ and the addresses $K$.

**Address isolation.** Set $B=3^{k+8}=6561T$. Take polynomials over $K$
with $T$ coefficients and send $a\in K$ to the first $k+8$ ternary
coordinates of its polynomial value. The map fits in $w$ coordinates
and every bucket has the same number of field values. For $t\le T$
distinct arguments, polynomial evaluation is a surjective linear map
from $K^T$ to $K^t$, by interpolation of degree at most $t-1$.
Its fibers have equal size. Thus a uniform polynomial gives independent
uniform bucket choices for these $t$ arguments.

If fewer than half of a fixed set of $t$ addresses are alone in their
buckets, more than $t/2$ belong to buckets of size at least two. Each
such bucket of size $b$ supplies $\lfloor b/2\rfloor\ge b/3$ disjoint
colliding pairs. Consequently there are $r=\lceil t/6\rceil$ disjoint
colliding pairs. For $t=1$ failure is impossible. There are at most
$2^t t^r$ choices for the pairs, by choosing their vertices and then a
matching on them. For a fixed choice the collision probability is $B^{-r}$.
The failure probability is therefore at most
$$
2^t(t/B)^r \le 2^t 4096^{-t/6}=2^{-t}.
$$
Choose $R=\lceil\log_2(4q^2)\rceil=O(k)$ independent polynomials.
The union bound over all nonempty sets of size at most $T$ is at most
$\sum_{t\ge1}(q\,2^{-R})^t<1$. Some family has, for each such set, a
map isolating at least half of its elements. The interpolation argument
works over any finite field. Only the equal-sized coordinate projection
is specified here using base three.

**Outer charts.** Set $G=64q/T$. Use arbitrary colorings of $K^2$ into
$G$ buckets. For $|Y|=t\le q$, a bucket is light when it contains at most
$T$ elements of $Y$. If fewer than half of $Y$ are in light buckets,
some $r=\lceil t/2\rceil$ elements go into at most $b=\lfloor t/(T+1)\rfloor$
buckets. The event is impossible if $b=0$. For a random coloring with
independent colors, the probability is bounded by
$$
\binom{t}{r}\binom{G}{b}(b/G)^r
\le 2^t G^b (b/G)^r
\le 2^{2t}64^{-t/2}=2^{-t}.
$$
The last inequality uses $b/G\le 1/64$ and $\log_2 G\le T+1$,
which holds for $k\ge 6$. With $R$ independent charts the union bound
over all nonempty sets of size at most $q$ is at most
$\sum_{t\ge1}(q^2 2^{-R})^t<1$. For each such $Y$ some chart
therefore puts at least half of $Y$ in light buckets. This argument
depends only on the size of the line domain.

## Operations on the encoded sets

Store three Boolean indicators per ternary coordinate. A singleton word
has exactly the indicator of its value set in each coordinate. A set of
words is encoded by the coordinatewise OR of their indicators. When
applying arithmetic to such indicators, require monotonicity in the
indicators and exact evaluation on singleton words.

For a digit operation $\circ$, its output indicator at $z$ is the OR
of $A_a\land B_b$ over pairs with $a\circ b=z$ in $\mathbf F_3$.
Lean verifies that ternary addition and multiplication each use 15 binary
gates on these indicators, including on inputs with several active
indicators. [Ternary digit operations](TernaryRails.lean)

Multiplication by a nonzero
constant permutes indicators. In a fixed basis, field multiplication is
bilinear with fixed ternary structure constants. Computing all coordinates
by summing the corresponding digit products takes $O(w^3)$ gates.
Addition takes $O(w)$ gates. For fixed $u$, the map
$(a,b)\mapsto au+b$ takes $O(w^2)$ gates using the matrix of
multiplication by $u$. A perfect hash equality test costs $O(k^2)$
gates by taking dot products and checking the specified bucket word.
A polynomial hash equality test costs $O(k^3T)$ gates by Horner
evaluation and checking the specified prefix. Every test has the required
monotonicity and singleton correctness by composition.

For a fixed hash family $H$, the **sketch** of $A$ consists of a
presence bit and the word indicators of the bucket $A\cap h^{-1}(b)$
for each $h\in H,b$. Write the presence bit as $P_{h,b}$ and the
indicators as $R_{h,b}$. Given a monotone predicate $E$ on indicators
that agrees with a predicate $e$ on singletons, use
$$
\operatorname{Lift}(E)=
\bigwedge_{h\in H}\bigvee_b \bigl(P_{h,b}\land E(R_{h,b})\bigr).
$$
If some $a\in A$ satisfies $e$, every hash passes in its bucket,
because the bucket indicators include those of $a$. If a hash in
$H$ is injective on $A$, passing it requires a present singleton
bucket, whose element satisfies $e$. Thus the lift tests
$\exists a\in A\,e(a)$ exactly when $|A|\le T$ and $H$ is the
appropriate perfect family. The statement also holds for empty $A$.

For $|A|\le T$ this operation constructs an exact sketch of a filtered
image of $A$. Use one lift for each desired presence bit and each digit
indicator. Its singleton predicate tests whether $a$ passes the filter,
whether its image lands in the specified target bucket, and, for a
digit indicator, whether the image has the specified digit. These tests
are implemented using the monotone word operations above. The target
family need only have the requisite singleton hash tests.

## Address intersection with a point column

Suppose $A\subseteq K$ with $|A|\le T$ is given by its exact perfect
sketch, and write $X(v)$ for the input at address $v$. Rebuild the
sketch for the small polynomial hash family. For each resulting bucket
$(h,b)$ compute
$$
V_{h,b}=P_{h,b}\land
\bigvee_{v:h(v)=b}
\left(X(v)\land\bigwedge_j R_{h,b}(j,\mathrm{digit}_j(v))\right).
$$
Each $v$ occurs in exactly one bucket per $h$. If a bucket has sole
member $a$, $V_{h,b}=X(a)$, since the encoding is injective.
Whenever $a$ is in the bucket and $X(a)=1$, the bucket test is true.

Use the perfect lift to construct a new perfect sketch of those
$a\in A$ for which $V_{h,h(a)}=1$ for every small hash $h$.
On a general word the filter is
$\bigwedge_h\bigvee_b(\mathrm{HashEq}_{h,b}\land V_{h,b})$.
For a fixed input the $V_{h,b}$ are already computed, so the filter
is monotone in its word indicators and has the prescribed singleton
interpretation. Every element with $X(a)=1$ survives. If there is
no such element, an isolating hash removes at least half of the set.
The survivors remain a subset of the starting set and still have size at
most $T$. Repeat with the same small family for
$\lfloor\log_2 T\rfloor+1$ stages. Taking the OR of the presence bits
in any final perfect-hash row tests $A\cap X\ne\varnothing$ exactly.

## The detector for an outer bucket

For a fixed bucket, let $L$ be the number of its potential affine line
labels $(a,b)$. OR the currently active line inputs into their
presence and digit indicators for the perfect family on $K^2$.
For each column $u\in K$, use the lift with the map
$(a,b)\mapsto au+b$ to build the perfect sketch of its address image.
Run the intersection test with $X(v)$ equal to the point input
$(u,v)$, and take the OR of the $q$ column results. With at most
$T$ active lines in the bucket, this detector is exactly the affine
incidence predicate in that bucket.

A perfect sketch has $O(kT^3)$ cells and $O(k^2T^3)$ individual
signals. Encoding the raw line inputs costs $O(k^2LT)$ gates, since
each label contributes $O(k)$ signals per perfect hash and empty
cells use a shared false signal. A lift over the perfect family costs
$O(kT^3)$ times the cost of its per-cell predicate plus one. The
following bounds allow recomputing the predicate for each target
signal.

| Operation in one point column | Gate count |
| --- | ---: |
| Project the line sketch to a perfect address sketch | $O(k^5T^6)$ |
| Rebuild the small sketch in one intersection stage | $O(k^6T^5)$ |
| Compute the table $V$ in that stage | $O(k^2q+kT)$ |
| Rebuild the filtered perfect sketch in that stage | $O(k^7T^8)$ |

For the second row, the small sketch has $O(k^2T)$ signals and each
per-cell test costs $O(k^3T)$. In the last row the filter checks
$O(kT)$ small buckets, so the per-cell predicate costs $O(k^4T^2)$.
There are $O(k)$ intersection stages and $q$ columns. The total for
the outer bucket is $O(k^8(q^2+qT^8)+k^2LT)$.

## The final circuit and the exact odd branch

Within the affine inputs, repeat the following round
$\lfloor\log_2 q\rfloor+1$ times. Compute a detector for every bucket
of every outer chart. Retain a line if its current bit is true and
if the detector in its own bucket is true in every chart.
On a false input with at most $q$ active lines, some chart has at
least half of the current lines in light buckets. Each such bucket
rejects, so the round removes at least half the remaining lines.
The final OR of the remaining line bits is false. On an incident
singleton pair every bucket containing the line is light, and its
detector accepts. The line survives every round. This argument also
implies acceptance of every positive input by monotonicity of the whole
circuit.

The static potential label counts $L$ sum to $q^2$ across the
buckets of each chart. Each round additionally uses $O(kq^2)$ gates
to update the line bits. With $O(k)$ charts, $O(k)$ rounds, and
$G=64q/T$, the total is
$$
O\!\left(k^{10}\left(q^3/T+q^2T^7+q^2T\right)\right)
=O(k^{10}q^{23/8})=o(q^3).
$$
More generally $q=T^c$ gives exponents $3-1/c,\ 2+7/c,\ 2+1/c$.
Each fixed integer $c>7$ suffices for sufficiently large $k$.

Use affine points $(u,v)$, $q$ slope points at infinity, and one
vertical point at infinity. A nonvertical affine line $(a,b)$ has
its $q$ affine points and its slope point at infinity. The vertical
line $u=c$ has its $q$ affine points and the vertical point at
infinity. The horizon has all $q+1$ points at infinity. Two affine
points determine either a vertical line or one slope and intercept.
An affine point and an infinite point determine the line of that
direction through the affine point. Two infinite points determine
the horizon. This gives $N=q^2+q+1$ points and lines, the required
line sizes, and unique joining lines.

Add the affine-line incidences with the slope points at infinity by
grouping line inputs by slope, at cost $O(q^2)$. Combine this detector
with the affine circuit as the first branch. The second branch tests
the vertical and horizon lines directly by ORs of their point inputs
and AND with the line input, also at cost $O(q^2)$. The branches
use disjoint line classes. Place their computations back to back
and append their OR. Every branch wire ignores some line from the
other class. Each input wire also ignores some line. A wire that
ignores a line $\ell$ cannot be both complete and sound in the Desk
sense. If it is complete, choose a point $p$ on $\ell$. The wire
accepts the singleton pair $(p,\ell)$, hence also the input with only
$p$ active. By monotonicity it accepts the all-points, no-lines
input, forbidden by soundness. The output of each branch rejects
all no-line inputs, so both branches are incomplete.

Eliminate constant true wires by propagating the constants through
AND and OR. Constant false and any padding use the allowed empty
wire type. Represent all signals by their sets of accepted inputs.
Mark every gate index, so any AND is allowed. If necessary, prepend
enough empty wires that $s\ge 2N-1$. The padded size is still $o(q^3)$.
For all sufficiently large $k$, the padded circuit has $100s<Nq$, with
$q\ge199$ odd. Hence $100|\mathrm{bad}|=100s<Nq$, and the strict size
cap follows from $q<100(\lfloor q/100\rfloor+1)$. The output wire is
indexed by $2N+s-1$.
The full output has the required singleton completeness and rejects
all false inputs with at most $q$ lines, in particular the maximal
false inputs in the posted statement. Every earlier wire fails at
least one of these requirements, and the last wire is an OR of two
incomplete wires. Thus these wire sets satisfy the premises of
L-meta-17798 while violating $N(q+1)\le 100s$.

The construction gives an existence proof for all sufficiently large $k$.

## An explicit order

Loose constants already give $sle 2^{100}w^{10}T^{23}$ including padding.
The perfect and small families have at most $8wT$ and $8w$ maps,
respectively. Consequently their cell counts are at most $2^7wT^3$
and $2^{16}wT$. Multiplying by the number of indicators and the
presence bit gives at most $2^{10}w^2T^3$ and $2^{18}w^2T$ signals.

A ternary digit operation uses at most 18 gates. Field multiplication
therefore uses at most $36w^3$ gates. Affine evaluation at a fixed column
uses at most $36w^2$, a perfect hash test at most $64w^2$, and a
polynomial hash test at most $64w^3T$. Counting the combination gates
in the lifts, the four per-column entries above are bounded by
$2^{26}w^5T^6$, $2^{34}w^6T^5$, $2^{18}w^2q$, and $2^{43}w^7T^8$.
In the third bound, each hash map uses at most $q(w+2)$ gates to compare
and combine the point inputs, plus at most one extra gate per bucket.
In the fourth bound, each test at a source cell checks at most
$2^{16}wT$ target buckets. Multiplying by the number of source cells
and target signals gives the stated bound.

There are at most $w$ address-elimination rounds and $q$ columns, so a
detector costs at most $2^{60}w^8qT^8+2^8w^2LT$ gates. The term in $L$
accounts for encoding the line inputs. There are at most $8w$ charts and
$4w$ outer rounds. The detector terms over all charts and rounds are
bounded by $2^{71}w^{10}q^2T^7+2^{13}w^4q^2T$. The line updates take
at most $32w^2q^2$ gates. The final ORs, the two extra incidence tests,
the false constant, and the padding cost at most $16q^2+2N$ gates.
Since $q=T^8$, the sum is less than $2^{100}w^{10}T^{23}$.

For $k=256$ we have $w=2^{11}$ and $100\cdot2^{100}w^{10}<2^{217}<T$.
Hence $100s<T^{24}=q^3<Nq$ at this order. The hash families at this
order are chosen by the existence arguments above. The Lean formalization
remains open.
[L-meta-17798](https://pequalnp.com/desk/row?gap=L-meta-17798)

## The last-AND case L-meta-17789

The same construction handles the sibling that requires a final marked
AND with two unsound inputs. Let $A$ and $B$ be the two branches above,
and use $F=A\lor B$ to denote their Boolean function. Choose an incident
pair $(p,\ell)$. The function $F$ contains $x_p\land y_\ell$ by
monotonicity and singleton completeness.

Replace the final OR by four OR gates and one AND. The four ORs compute
$A\lor x_p$, $(A\lor x_p)\lor B$, $A\lor y_\ell$, and $(A\lor y_\ell)\lor B$.
The last AND takes the second and fourth wires and computes
$$
(F\lor x_p)\land(F\lor y_\ell)=F\lor(x_p\land y_\ell)=F.
$$
Each of the four ORs is unsound. For the ORs containing $x_p$, use
the all-points input with no lines. For the ORs containing $y_\ell$,
use the single line $\ell$ and the set of all points outside $\ell$.
Every wire preceding these four ORs still ignores a line of the other
branch as above. The new last AND belongs to the marked set.

The change adds four gates to the circuit with last OR. At $k=256$ the
explicit budget leaves $100(s+4)<Nq$. This proves the paper refutation
for the exact last-AND sibling as well. Lean verifies the transformation
of the final gate and its output conditions. The construction of the
full counterexample still has a paper proof.
[L-meta-17789](https://pequalnp.com/desk/row?gap=L-meta-17789) ·
[Lean verification](FinalAnd.lean)
