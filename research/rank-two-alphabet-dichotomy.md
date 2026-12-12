# An alphabet criterion for rank-two addressed cuts

Fix a finite chain of width $q$ and a finite alphabet of nondecreasing
rank-two maps. A letter $f$ has kernel boundary $k_f$ and outputs
$\ell_f<h_f$. It sends inputs below $k_f$ to $\ell_f$ and the rest to
$h_f$. For safe layered words with rank two on every nonempty interval,
form the directed graph on letters with edge rule
$$
 f\longrightarrow g\quad\Longleftrightarrow\quad \ell_f<k_g\le h_f .
$$
In each cyclic strongly connected component, write its cyclic classes
as $S_i$, indexed modulo its period $d$, with edges from $S_{i-1}$
to $S_i$. Check these inequalities in every phase:
$$
 \max_{f\in S_{i-1}}\ell_f < \min_{g\in S_i} k_g,
 \qquad
 \max_{g\in S_i} k_g \le \min_{f\in S_{i-1}} h_f . \tag{1}
$$

- If every inequality holds, every safe word has a coherent cut of
  size $O(a+1)$ as a most-significant-bit-first OBDD, with $a$ the
  number of address bits. The cut is constructible from an SLP in
  polynomial bit time.
- A failed inequality lets the fixed alphabet realize every
  bounded-fan-in Boolean circuit at a fixed probe in **every** coherent
  cut of a polynomial-size grammar. Each input occupies a bounded
  number of address coordinates in one fixed-size interval. If the
  offending period is a power of two, each input occupies exactly
  one coordinate. This applies to any hard alphabet of width at most
  four.
- In the second case there are explicit families requiring exponential
  most-significant-bit-first OBDD size for every cut. The closure of
  the forced labels under projections is exactly $\mathsf{P/poly}$.
  A polynomial De Morgan formula bound for some cut of every
  such grammar is equivalent to nonuniform
  $\mathsf{P/poly}=\mathsf{NC}^1$.

The phase restrictions are essential for alternating words. At
width five an odd period can prevent single-coordinate projections
even though projections with bounded copies are universal.

## Why the graph loses no information

Composition preserves rank two exactly when $g$ sends the outputs
of $f$ to distinct points, which is the edge rule. Induction along
a compatible path gives the kernel of its first letter and the
image of its last. The low and high values keep their track order.
[Finite Lean proof](RankTwoThresholdCuts.lean)

In a word $f_0,\dots,f_{N-1}$, layer $t$ is before $f_t$. The actual
start determines one track, included in every coherent cut. If
the opposite last output is forbidden, all states that follow the
opposite track from an earlier layer are excluded. That preimage
is the corresponding kernel class of the next letter. If the
forbidden point lies outside the last image, one can include all
earlier states and omit just the forbidden point in the last layer.

## Cuts in the feasible case

For the low track, an interior layer $t$ can use the prefix
with threshold $m_t$ whenever
$\ell_{f_{t-1}}\le m_t<k_{f_t}$. Inside a cyclic component use
$m_t=\max_{f\in S_{i-1}}\ell_f$ for $f_t\in S_i$. At a
component boundary use $\ell_{f_{t-1}}$, valid by compatibility.
Layer zero uses the start as threshold and the final layer uses
the last low output. Each selected state before a letter maps
to its low output, which is included in the next prefix.
For the high track use suffixes satisfying
$k_{f_t}\le m_t\le h_{f_{t-1}}$, choosing
$m_t=\max_{g\in S_i} k_g$ inside a component. The endpoint and
boundary choices use the actual high track and the start.
An acyclic singleton needs only the boundary rules.
[Lean](RankTwoThresholdCuts.lean)

Each successive component occupies one interval of addresses.
There are at most as many boundaries as alphabet letters, and
phase inside a component is the address modulo the component
period, with an offset fixed by entry. Binary comparisons
with constants and residues modulo a fixed integer are
constant-memory scans. Their product over this fixed number
of tests gives the $O(a+1)$ OBDD bound. For an SLP, compute
each rule's length and the set of components present. Descend
to the extremes of each component to recover its interval and
entry phase without expanding the word.

## A failing phase forces an arbitrary binary word

Suppose the low-track inequality fails in phase $i$. Choose
$f_1\in S_{i-1}$ with maximal low output and take the probe
$p=\ell_{f_1}$. Use any internal outgoing edge $f_1\to g_1$.
At this boundary $p$ is on the actual low track, so the label
is forced to one. Choose $g_0\in S_i$ of minimum kernel boundary
and any internal incoming edge $f_0\to g_0$. Here $p\ge k_{g_0}$,
so it follows the opposite track and the label is forced to zero.
For failure of the high-track inequality use a preceding letter
of minimum high output and a next letter of maximum kernel
boundary. The probe equals that minimum high output and the
good track is high.

Fix an anchor letter $z$ in the component. The two marked edges
can occur at the same positive offset $j$ of equal-length closed
walks at $z$. In detail, pick $j$ so that both paths from $z$ to
$f_b$ can have length $j-1$. Pick $L$ so that both paths from
$g_b$ back to $z$ can have length $L-j$. A path between two given
vertices exists at every sufficiently large length in its
prescribed residue modulo $d$. For this fact take a fixed
connecting path and precede it with closed walks at its start.
Finitely many closed walk lengths have gcd $d$. After division
by $d$, their nonnegative sums contain all large integers:
take one representative of each residue modulo one generator,
then add multiples of that generator. Since the respective
endpoints are in the same phases for the two choices of $b$,
the lengths $j,L$ can be uniform. One can choose $L$ a power of
two when $d$ is a power of two.

Replace each bit of a compressed word $W$ by the corresponding
length-$L$ block, listing the consecutive vertices of its closed
walk except the repeated anchor. The blocks concatenate
compatibly. At layer $Lt+j$ the probe is forced to $W[t]$.
Choose the actual start on the good track and forbid the
opposite final output. The grammar overhead is constant for
a fixed alphabet. If power-of-two layer count is desired, pad
with repetitions and a prefix of a fixed anchor walk and
choose the forbidden point from the final letter after padding.
All marked probes remain in the original blocks.

## Circuit and OBDD consequences

Use the [greedy register construction](slp-cut-projection-universality.md)
for $W$. Its address $T(x)$ consists of fixed digits and one variable
per source digit in a power-of-two base. Increasing the base from
$16$ to a larger fixed power of two preserves the carry and
separation inequalities. Choose the base greater than $L$. Then
$LT(x)+j$ occupies disjoint digit intervals, and a variable is
copied only into the one bits of the fixed binary representation
of $L$, within one interval. For $L$ a power of two it occurs once.
The construction uses the connection between superincreasing
subset sums and compressed querying, and adds the rank-two phase
condition. [Compressed querying](https://logic.pdmi.ras.ru/~yura/papers/lifshits2006querying.pdf)

For an explicit OBDD lower bound take equality of two $m$-bit
strings, with source digits ordered so that the first string
precedes the second. The $2^m$ first strings leave $2^m$
different residual functions of the second string. In a
most-significant-bit-first OBDD, fixing the first string and
address constants must therefore lead to $2^m$ distinct nodes
or terminals before the second string is read. Copies within
one digit interval preserve this argument. The original
circuit has linear size, giving $2^{\Omega(a)}$ nodes.

An ordinary polynomial-size cut is obtained by evaluating a
suffix via descent through the SLP with stored length and product
of each sibling. Test whether the suffix avoids the forbidden state.
Projecting a small formula for a cut gives a small formula for the
original circuit, and a polynomial conversion of general circuits
to formulas would apply to the suffix circuit.

## When one address coordinate per input is possible

Inside a cyclic component, letters with the same kernel boundary
have the same incoming neighbors, hence the same cyclic phase.
A failing phase must have at least two boundary values. Indeed,
with one boundary value, all preceding letters straddle it.
A failing component of period $d$ therefore needs at least
$d+1$ distinct boundaries, while there are only $q-1$ boundaries
on the chain. For width at most four a failing period is one
or two. The [width-three classification](width-three-rank-two-alphabets.md)
also identifies every minimal hard alphabet.

Width five admits a period-three obstruction. With tuples
$(k,\ell,h)$ take
$$
 A=(4,0,1),\quad B=(4,1,2),\quad
 C=(1,2,3),\quad D=(2,2,3),\quad E=(3,3,4).
$$
The only edges are $A\to C$, $B\to D$, $C,D\to E$, and $E\to A,B$.
Encode zero by $ACE$ and one by $BDE$, and probe state $1$ at
offset one. For start $0$ and final forbidden state $4$, state
$1$ is the actual low output in the one block and follows the
opposite track in the zero block. Hence $3T(x)+1$ computes the
circuit using two copies of each input bit.

For any safe word over this alphabet, a forced-one probe is
reachable from the start, since forward singletons give a
coherent cut. The possible outputs at positive layers in the
three previous-letter phases are $\{0,1\},\{2\},\{3\}$ on
the low track and $\{1,2\},\{3\},\{4\}$ on the high track.
For either choice of track, a fixed probe is forced to one
only in one residue class of positive layers modulo three.

A binary address projection using nine or more variables
exactly once has address modulo three given by a constant
plus a sum with coefficients $\pm1$ on the input variables.
Choose five variables with the same sign and set all the
others to zero. Weights one, three and five on these variables
have odd parity and visit all three address residues. One
positive-layer residue and a possible extra initial layer
cannot cover them. This palette thus fails to force parity
with a single-coordinate projection, despite its circuit
universality with bounded copies.

Lean checks the local rank-two normal form and both
threshold-cut constructions. The component argument, width
bound, grammar encoding and size estimates are proved in text.
