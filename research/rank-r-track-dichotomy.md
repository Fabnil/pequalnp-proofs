# An alphabet criterion for ordered cuts at fixed rank

Fix a finite ordered state space, a fixed alphabet of nondecreasing
maps of rank $r$, and two distinct track ordinals $u,b\in[r]$.
Consider safe SLP words whose nonempty contiguous products all
have rank $r$. The initial state is in the first letter's class
$u$, and the forbidden state is the last letter's output of
ordinal $b$.

The minimum size of a suitable cut has the following dichotomy.
It is governed by a finite graph on the alphabet's strongly
connected components and the $r$ track indices.

- If the good ordinal cannot reach the forbidden ordinal in the
  graph defined below, an $O(a+1)$-size most-significant-bit-first
  OBDD cut exists for every such word with $a$ address bits. It is
  constructible from the grammar in polynomial bit time.
- If the reachability test succeeds, any bounded-fan-in circuit
  can be encoded in a fixed grammar with a list of constantly
  many probes. Every coherent cut realizes the circuit by at
  least one of the listed address projections, with the
  choice of probe independent of the circuit's input.
  In particular some linear-size circuits give grammars
  for which every cut needs $2^{\Omega(a)}$ OBDD nodes.
  A polynomial De Morgan formula bound for a suitable cut of
  every such grammar is equivalent to nonuniform
  $\mathsf{P/poly}=\mathsf{NC}^1$.

This extends the [phase criterion at rank two](rank-two-alphabet-dichotomy.md).
At rank three, also tracking which ordinals have already been
included is necessary. Testing each component in isolation can
miss the obstruction.

## The finite test

Write $\kappa_f(x)$ for the ordinal of $x$'s kernel class for
letter $f$, and $v_f(i)$ for its $i$-th output in order. The
compatibility graph on letters has $f\to g$ precisely when
$\kappa_g(v_f(i))=i$ for every $i$. Indeed, adjacent composition
preserves rank exactly when this map on ordinals is injective.
A nondecreasing injection of a finite chain into itself is the
identity. On a compatible word the image after any nonempty
prefix is the image of the last letter in that prefix, and
each ordinal follows itself. Thus pairwise compatibility is
equivalent to rank $r$ on all nonempty intervals.

For a cyclic strongly connected component $B$, take its partition
into cyclic phases modulo the period. Define a relation $\Gamma_B$
on the track ordinals by
$$
i\longrightarrow j
\quad\Longleftrightarrow\quad
\kappa_g(v_f(i))=j
\text{ for some } f,g \text{ in successive phases of }B.
$$
The maps in this formula need not occur next to one another.
They represent two possible contexts at the same phase of a
layer. In an acyclic singleton put $\Gamma_B$ equal to the
identity relation.

The graph for the test has vertices $(B,i)$. It uses the edges
$(B,i)\to(B,j)$ from $\Gamma_B$, and $(B,i)\to(B',i)$ for edges
of the condensation DAG of the alphabet. The hard case holds
if some $(B,u)$ can reach some $(B',b)$. One may prescribe
first or last letters by constraining the starting and ending
components in this test. Fixed connecting paths inside components
then attach the prescribed letters. If the final forbidden
state lies outside the last image, all nonfinal states can be
included and the final layer can just omit the forbidden state.

## Active tracks and small cuts

At a positive layer, call an ordinal active if the corresponding
output of the preceding letter is in the cut. Along a compatible
word, active sets only grow. A cut starts with track $u$ active
and ends with $b$ inactive.

Suppose a set $S$ should remain active throughout a cyclic
component. At an internal layer in phase $j$, the cut must
contain every preceding output $v_f(i)$ for $i\in S$ that
can appear at that phase. It may use only states whose next
kernel ordinal is in $S$. A common phase-dependent choice is
possible exactly when $S$ is closed under $\Gamma_B$. Take
the union of the specified preceding outputs. For each
possible next letter this union lies in the kernel classes
with ordinal in $S$. [Checked finite statements](RankTrackCuts.lean)

For the successive components of a word, start with $S=\{u\}$
and replace $S$ by its reachability closure under $\Gamma_B$
at every component entry. This is the least increasing
sequence of locally feasible sets. If the test is easy,
none of these sets contains $b$. Inside each component use
the phase cut just described. At a boundary layer before
entry to a new component, use the preceding images of the
new active set. This contains all previously selected
images, and compatibility sends them along their own
ordinals. Take just the start at the first layer and take
the final images of the last active set at the last layer.
The chosen labels are closed under every transition and
omit the forbidden state.

The component intervals occur in condensation order, so
their number is bounded by the alphabet size. As in rank two,
their boundaries and starting phases can be computed by
SLP descent using lengths and the sets of letters in each
production. Reading an address from its most significant bit,
comparisons with fixed endpoints and residues modulo fixed
periods need constant memory. The selected phase tables are
also fixed size. This gives the stated OBDD and uniform
construction.

## A track chain gives hard restrictions for every cut

A path in the test graph from good to forbidden can be
represented by a succession of nonidentity implications
$i\to j$ within cyclic components, in condensation order,
joined by paths of compatible letters. Consider one such
implication with witness $p=v_f(i)$ and $p\in\kappa_g^{-1}(j)$.
In one context the preceding letter is $f$. In another the
following letter is $g$. These are contexts at the same
phase, so one can put them at the same offset of equal-length
return blocks, exactly as for the rank-two construction.
To see this, choose a common anchor letter and fix paths
from the anchor to $f$ and to $g$. Their lengths differ by
one modulo the period. The lengths of closed walks at the
anchor have that period as their gcd. A finite subset already
has the same gcd, and its nonnegative integer combinations
include all sufficiently large multiples of the period.
Padding at the anchor therefore puts $f$ and $g$ at offsets
$j$ and $j+1$ in their respective blocks. Return to the
anchor in both blocks, then pad their ends to a common
length. The first context gives a one
at probe $p$ whenever $i$ is active on entry to the full
segment. The other gives a zero whenever $j$ is inactive
on exit, since selecting $p$ would activate $j$.

Fix any binary word $W$ with an SLP. For each implication,
replace the bits of $W$ by the corresponding return blocks
and place one resulting segment along the chosen component
route. Connect segments by fixed paths. Begin at a state
on track $u$ and forbid the final image of $b$. If a cut
ever activates an implication's source by segment entry,
then either its target is active at segment exit or that
segment's probes read the entire word $W$. Since activity
persists, if no segment read $W$ then $b$ would be active
at the end. Thus one of the designated projections gives
the whole $W$ in every cut. The index of the segment can
depend on the cut and is independent of the queried bit.
[Checked finite extraction](RankTrackCuts.lean)

Use the [greedy circuit word](slp-cut-projection-universality.md)
of length $N$ a power of a fixed power-of-two radix $B$.
The greedy weight construction works for every $B\ge16$
by replacing each register weight $16^i$ by $B^i$.
A probe in segment $e$ has address
$$
N K_e+c_e+L_e T(x)+j_e .
$$
Here $K_e$ is the sum of the previous block lengths, $c_e$
is the fixed connector length already traversed, and $L_e,j_e$
are the current block length and probe offset. The variable
source digits of $T(x)$ are zero or one. Choose $B$ larger
than every $L_e$ and $c_e+j_e$. The high offset $N K_e$,
the low offset $c_e+j_e$ and the scaled source digits
occupy disjoint radix positions. This is a projection with
bounded copies of each input in one digit interval. If all
used periods are powers of two, the block lengths can be
powers of two and each input is used once.

The words and their fixed connectors have polynomial-size
SLPs and $a=O(s)$ address bits for circuit size $s$. For the
OBDD lower bound use equality of two $m$-bit strings,
ordering all digits of the first string before those of the
second. Cutting a diagram between the strings leaves $2^m$
distinct residual functions. This applies to whichever of
the finitely many projections reads the circuit. The
suffix-evaluation cut always has an ordinary polynomial-size
circuit, giving the formula-bound equivalence. Precompute
the length and transition product of each grammar production.
A suffix query descends at most one boundary branch per
level and multiplies at most one complete sibling's product
per level. Thus the query takes polynomial bit time in the
grammar encoding and the address length, with the grammar
fixed across all queried addresses.

## A single forced probe differs from a hard cut

A probe forced to one is reachable from the actual start.
A probe forced to zero follows the suffix to the forbidden
point. For a single probe to give both values in the same
phase by the preceding construction one needs a direct
implication from good to forbidden. The test for small cuts
uses a path of implications. Even in width four and rank
three the two tests differ, and in width five the path can
require more than one component.
[Two explicit examples](rank-three-track-examples.md)

The usual rank test uses only the images and kernels of
two adjacent letters. The additional graph compares output
states against kernels in different compatible words, and
propagates the resulting inclusions through a persistent
sequence of active track sets. This is a cut condition.
Ordinary compressed-word queries recover the actual letter
at a given address and do not impose these inclusions.
[Compressed word queries](https://logic.pdmi.ras.ru/~yura/papers/lifshits2006querying.pdf)

The finite normal form, common-layer criterion, monotone
activity and extraction from a chain are checked in Lean.
The component criterion, compatible blocks, address
projections and size consequences are proved in text.

## The cost of reading the current letter

Suppose the full-letter query $t\mapsto f_t$ is provided
as a circuit, formula, or most-significant-bit-first OBDD
of size $s$, over a fixed alphabet. One query already gives
the greatest coherent cut. At any nonterminal address $t$,
include precisely the states $x$ with $\kappa_{f_t}(x)\ne b$.
At the terminal address include every state except the
forbidden state. Compatibility retains the ordinal of the
first transition on the rest of the suffix, so every omitted
state runs to the forbidden state. Every included state stays
included and the chosen start is included. The last address
comparison and the fixed state lookup add $O(a+1)$ size.
If a point-evaluation query supplies only one state's image,
circuits and formulas can reconstruct the letter with a
fixed number of copies. For OBDDs the corresponding product
construction has polynomial size at fixed state-space width.
[Checked greatest-cut lemma](RankTrackCuts.lean)

Consequently any lower bound in this constant-rank,
fixed-alphabet setting is also a lower bound for indexing
the current letter in the same model, up to the above cost.
The hard SLPs have a short shared description, but their
indexed letters can already be hard in the fixed-order OBDD
model. To force substantially harder cut labels while the
transition query stays cheap requires a different rank
assumption or a different way of giving the transitions.
