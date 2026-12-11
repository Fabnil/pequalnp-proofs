# Every safe ordered width-three word has a polynomial DNNF cut

Let an explicit layered graph have \(L\) layers of transitions on the
ordered states \(0,1,2\). Each transition coordinate \(f_t(q)\) is
fixed or selects between two public successors by reading one fixed
raw bit. Different coordinates of a layer may read different bits.
The set of names and their locations are part of the description.
A name may occur at arbitrarily many coordinates. Suppose each
assignment gives nondecreasing transition maps and the graph is
safe for every assignment, with fixed start and forbidden sets.

There is a deterministic polynomial-time construction of a DNNF
for the whole coherent cut, of size \(O((L+1)^4)\). In particular,
width four is the minimum for the exponential DNNF lower bound in
this explicit model, even when the width-four program reads each
bit at only three layers and has rank at least two at every prefix.
The width-three FBDD lower bound uses a function that a DNNF can
represent compactly. [Width and rank separation](path-partition-rank-boundary.md)

## Preimages of one interval

Take the canonical backward cut. Its label at a layer is membership
in the preimage of the final allowed states under the suffix. It
contains every start and avoids the final forbidden states. With an
empty start set the zero cut suffices, so take the start set to be
nonempty. Every suffix has a nonempty preimage of the allowed set on
every assignment. The actual run from one start supplies a state in
that preimage.

Write the final allowed subset of \(\{0,1,2\}\) as an interval
\([a,b)\) or its complement, where \(0\le a\le b\le3\). This covers
all subsets. For a selected nondecreasing map \(f\), let
\(g_f(k)=|\{q:f(q)<k\}|\). It is a nondecreasing map on the four
sizes \(0,1,2,3\) fixing 0 and 3. The preimage of the first \(k\)
states is the first \(g_f(k)\) states. Thus, going backwards from
the end, replace the endpoint pair by \((g_f(a),g_f(b))\) at
each layer, keeping the interval or complement convention.
By safety, diagonal pairs are excluded in the interval convention
and \((0,3)\) is excluded in the complement convention. A diagonal
in the complement convention and \((0,3)\) in the interval
convention give an all-allowed set and stay all-allowed.

The only off-diagonal pair with two interior endpoints is \((1,2)\).
When the reverse update starts there, consider the first layer
where it leaves and the exact pair at that layer. There are \(O(L+1)\)
cases, including no departure. The pair \((g_f(1),g_f(2))\)
specifies the numbers of zeros and zero-or-ones in the image list.
Since the list is nondecreasing, these numbers uniquely specify
the ordered table of \(f\). Thus each case says that specified
layers select specified tables. A fixed output at a coordinate
constrains at most one raw bit. Accumulating all these constraints
makes the case a subcube, or detects inconsistency. All cases admit
an explicit polynomial-time construction.

## After the first departure

In the cases where membership still needs computation, one endpoint
is fixed at 0 or 3. The other moves in \(\{1,2\}\) until it reaches an
extreme. One extreme would make the preimage empty and is excluded
on the whole subcube. The other makes all states allowed and has
absorbing effect. For example for the interval \((a,b)=(0,b)\),
\(b=0\) is excluded and \(b=3\) accepts everything. For its
complement the two roles reverse. For \((a,3)\) the directions
reverse once more.

Project the moving endpoint to \(1,2\) by clamping each update to
that range. The first hit of the accepting extreme agrees in the
clamped and unclamped runs up to the step at which clamping first
changes the value. Membership is therefore an OR of all possible
accepting hits of the clamped run and the final membership test for
its clamped endpoint. If a hit already occurred, later terms cannot
change the OR.

The projected update is 2 exactly when \(g_f(k)\ge2\), equivalently
\(f(1)<k\). It therefore depends on a single raw bit even for a layer
with state-dependent query locations. With the preceding queried
bits fixed, the two-state map is identity or constant. In fact,
for either raw value \(f(1)=0,1,2\) gives respectively constant 2,
identity, or constant 1 on \(1,2\). The projected state at any time
is determined by the last enabled nonidentity. Scanning blocks
backwards gives a decision list of length \(O(L+1)\). Each guard
either determines the answer, imposes a value on its continuing
branch, or can be skipped. Repeated raw tests use the pinned value
on the continuing branch. The result is a syntactically read-once
branching program.

A hit of the lower extreme is the event \(f(0)\ge k\), and a hit of
the upper extreme is \(f(2)<k\). In either case split on the one
relevant guard bit, if any, and pin it in the preceding decision
list. Pin all case literals as well. Thus each term at a given
address has a size \(O(L+1)\) DNNF, using the usual conversion of a
read-once query to the OR of its two literal-AND-child branches.
Each resulting function uses only unpinned bits. AND with the
case literals and the extra hit literal is decomposable, after
removing duplicate literals. OR over \(O(L+1)\) exit cases and
\(O(L+1)\) hit or final terms per case. This costs \(O((L+1)^3)\)
at one address. Conjoin each address condition, which uses disjoint
address bits, and OR over all valid addresses for \(O((L+1)^4)\)
size. The construction never uses a precomputed truth table over
raw input assignments.

Lean checks the finite preimage rule, the identification of ordered
tables, the classification of exits, the two extremes on either
side, and the correctness of the OR of clamped hits. The explicit
subcube and DNNF construction and its size analysis are above.
[WidthThreeSafeCut.lean](WidthThreeSafeCut.lean)
