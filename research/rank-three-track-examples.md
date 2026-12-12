# Two exact-rank-three examples requiring sticky track sets

Consider nondecreasing transition tables on a finite chain with every
nonempty interval product of rank three. Number the image tracks in
increasing order from zero. Through any compatible successor letter
the tracks keep their ordinals. An included image track stays included
at every later layer of a coherent cut. The start lies on the good
track, which is always included. The final forbidden state lies on the
bad track, which can never be included. The membership of the middle
track can only increase.

Both examples below use constant transition tables and no raw input
queries. Each encodes any binary word $W$ of length $N$. Every cut
has one of two fixed projected restrictions equal to $W$, as decided
by a single middle-track label at the junction. The winning restriction
can depend on the cut. In both examples the states occurring on the
actual trace and the states on a forbidden suffix fiber are disjoint.
The forward reachable set and backward safe set are both coherent
cuts. A label forced in every cut therefore needs actual reachability
for value one and a forbidden suffix for value zero. No single fixed
state can have both forced labels in these examples.

## A transitive conflict in one component at width four

Let
$$
F=0122,\qquad G=0012,\qquad H=0233,
$$
where a letter is listed by its images on $0,1,2,3$.
The compatible edges are $F,G\to F,H$ and $H\to G$, so this is
one component of period one. Ordinal two is good and ordinal zero
is bad.

For a fixed selection of tracks within this component, the reached
image states must all be included, and any state that maps into
an omitted track must be excluded. The same address phase has
two off-diagonal implications relevant here. State $2$ is the
good image under $F$ and $G$. When $G$ comes next, state $2$
maps to ordinal one. Hence $2\to 1$ is an implication between
selected ordinals. State $1$ is the middle image of $F$ and
$G$, while under next letter $G$ it maps to ordinal zero.
Thus $1\to 0$ is an implication. There is no direct $2\to 0$:
good images are $2,3$, and the bad fiber of every letter is
contained in $\{0,1\}$. The two implications together make every
fixed track set for this good–bad pair infeasible.

Use base image $(0,1,2)$. The blocks for bits one and zero are
$FFFF$ and $HGFF$, respectively. Their full products fix all
three base states. At the probe after the first letter, the one
block reaches $2$ from the good track. In the zero block, state
$2$ goes to the middle base state through the rest of the block.
State $1$ instead goes to the bad base state through that
suffix. In the one block the middle track reaches state $1$.
Encode $W$ once with probe $2$, then a second time with probe
$1$. If the middle track is omitted at the junction, the first
restriction reads $W$: good forces the ones, and omission of
middle forces the zeros. If middle is included at the junction,
the second restriction reads $W$: middle forces the ones, and
bad exclusion forces the zeros.

For comparison, the width-four alphabet $0112,0133$ has only
off-diagonal implication $2\to1$. For the same chosen ordinal
pair, the reachable singleton track set $\{2\}$ fails the
phase test, but its enlargement $\{1,2\}$ passes. The constant
cut omitting state $0$ works. Width three at rank three has
only the identity, so width four is minimal for either phenomenon.

## A conflict across separate components at width five

Use the two components
$$
A_0=00224,\qquad A_1=12224,\qquad
B_0=01133,\qquad B_1=02333.
$$
Within each component its zero letter can precede either letter,
and its one letter can only precede the zero letter. There is one
cross edge $A_0\to B_0$, and no edge from the $B$ component
to the $A$ component. Both periods are one. Take good ordinal
zero and bad ordinal two.

The only off-diagonal implication in the $A$ component is
$0\to 1$: state $1$ is its good image after $A_1$, but maps
to middle when $A_1$ comes next. Thus $\{0,1\}$ is feasible
there. In the $B$ component, the only off-diagonal implication
is $1\to 2$: state $2$ is the middle image after $B_1$, but
maps to bad when $B_1$ comes next. Here $\{0\}$ is feasible.
A passage through the two components in order would have to grow
the first set into the second, which is impossible.

At base $(0,2,4)$ use $A_1 A_0^3$ for bit one and
$A_0 A_1 A_0^2$ for bit zero, probing state $1$ after the
first letter. The one block reaches the probe from the good
track, and the probe in the zero block maps to the middle base
state through the block suffix. At base $(0,1,3)$ use
$B_1 B_0^3$ and $B_0 B_1 B_0^2$, probing state $2$.
There the one block reaches the probe from the middle track
and the zero block sends the probe to the bad base state
through the block suffix. Both pairs of blocks return their
three base states. The connector $B_0$ takes the first base
to the second in ordinal order. The same junction check proves
that either the $A$ or the $B$ restriction reads $W$ in
every cut. Actual good states are in $\{0,1\}$; bad fibers and
the forbidden terminal state are in $\{2,3,4\}$. Thus the
obstruction uses a choice of restrictions and cannot be replaced
by a varying forced label at a single fixed state.

Here is a reason this route obstruction is new at width five
for rank three. At width four, a rank-three table is specified
by its missing image point $h$ and adjacent kernel merge
$\{k,k+1\}$. A letter of merge $k$ can follow exactly image
holes $k,k+1$. Comparing an image of hole $h$ with a kernel
of merge $k$ only gives adjacent ordinal implications. The image of ordinal $i$ is
$i+\mathbf 1_{i\ge h}$, and the kernel subtracts one from every
state above $k$. Its upward arrows $i\to i+1$ are precisely the indices
$h\le i<k$. Distinct cyclic components have disjoint image-hole
sets: two letters with the same image have the same successors,
so if both lie on cycles each can follow a route from the other
back to its own letter.

Up to reflection a route-only obstruction at rank three would
need $0\to1$ from an earlier component and $1\to2$ from a
later component. The earlier arrow needs hole $0$ and merge
$k\ge1$. If $k=2$, that same comparison yields both arrows
inside the earlier component. Thus $k=1$. The later arrow
needs image hole at most $1$; disjointness makes that hole
$1$. But a letter with hole $1$ can precede the earlier
letter of merge $1$, giving an edge back to the earlier
component. This contradicts a route through distinct components.

## Address accounting and verification

Prefix the word with the first base's idle table, concatenate
the first $N$ four-letter blocks, append the connector, and
then concatenate the second $N$ blocks. The initial state is
the good state in the first base, and the terminal forbidden
state is the bad state in the second base. Append idle copies
in the second base. Every interval product has rank three:
the whole word sends the three base states to distinct states,
so no interval can merge them, and every letter has rank
three. The start is safe.

When $N$ is a power of two, padding by $8N-3$ copies gives
$16N$ layers. The two probe addresses are $4t+2$ and
$4N+4t+3$, each obtained by inserting constant bits in the
binary encoding of $t$. The grammar expands $W$ by a
constant-size substitution twice and adds an $O(\log N)$
idle run. Applying the [binary SLP circuit encoding](slp-cut-projection-universality.md)
gives the corresponding lower bound transfers on arbitrary fixed
Boolean circuits without copying address variables. The
construction needs both strips of the word, but only one query
after a constant-cost inspection of the cut at the junction.

[StickyRankThree.lean](StickyRankThree.lean) checks the tables,
all return and probe conditions, the compatible edges, safety,
the exact rank of every interval, and the disjunction of the
two forced whole-address restrictions. The finite-cut
interpretation of the implication graphs, the minimum width
argument for the route obstruction, and the grammar and circuit
accounting are given in the text.
