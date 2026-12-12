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

## A fixed address in a grammar-compressed word

The same fixed-address upper bound is polynomial in the compressed
description for a straight-line grammar. Terminal rules name fixed
table templates, with one fixed raw bit or a constant per coordinate.
A terminal uses the same raw names in every occurrence. Slice the
grammar at the specified layer and reverse the suffix. Binary lengths
and the at most one partial child per level specify the slice with
polynomially many rules. Let \(B\) be the number of templates and
\(S\) the resulting number of rules.

The first departure from \((1,2)\) is at the first occurrence of
a template, since earlier occurrences of the same selected table
would already have caused departure. Thus there are \(O(B+1)\)
subcube cases. Requiring every earlier template to be the identity
imposes unary coordinate constraints, and specifying the exit pair
fixes the exiting table. Within a case the remaining reverse tail
is another grammar slice.

After clamping, the moving endpoint follows identity or reset
letters. Consider a hit of the accepting extreme at template \(T\)
from live value \(r\). If the preceding clamped trajectory has no
reset, the first occurrence of \(T\) in the tail is a sufficient hit
candidate. Its conditions are that every template strictly before
it is an identity after clamping and that the specified boundary
coordinate of \(T\) hits the extreme from \(r\).

Otherwise let \(R\) be the template of the last preceding clamped
reset, which resets to \(r\). Use the first \(T\) strictly after
that occurrence of \(R\). There is no selected reset between them.
The two occurrences are adjacent in the projection to the names
\(R,T\). For \(R=T\) these are consecutive occurrences of that one
name. In any grammar rule \(X=YZ\), at most one such adjacent pair
crosses its child boundary. The two endpoints are the last
selected name in \(Y\) and the first selected name in \(Z\).
Every adjacent pair is either internal to a descendant or crosses
one such rule. Consequently there are only \(O(S)\) relevant
sets of gap templates for each ordered \(R,T\) pair. Compute these
sets from the first and last relevant templates in each child and
the intervening prefix or suffix. No traversal of the expanded
positions is needed.

For each gap impose the reset to \(r\), the hitting test, and
identity after clamping for every template in its interior.
These conditions constrain individual raw bits and define one
subcube. Inconsistent conditions discard the term, including
when a raw name is shared by the reset and hit coordinates.
For the final live test retain the last occurrence of each
template and sort those occurrences backwards. The last enabled
reset is determined by a decision list of \(O(B+1)\) tests, even
if the binary horizon is exponential.

The same OR over success hits and the final live test now
gives a DNNF of size polynomial in \(S+B\) for the specified
address, with a uniform polynomial-time construction of that
circuit. This claim fixes the address before constructing the
DNNF. Combining the circuits for every binary address can
require exponential size even when there are no raw bits.
[Compressed binary-address separation](slp-addressed-cut-lower.md)
