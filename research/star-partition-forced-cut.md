# Three occurrences force an exponential cut representation at width four

There is a family of safe deterministic ordered layered graphs with one
fixed probe address, a single fixed start and a single fixed forbidden
state. The family has \(N\) Boolean input bits, \(O(N)\) explicit layers,
and width four. Each bit is queried at exactly three fixed layers.
For every assignment, every coherent cut has the same bit at the
probe. The resulting Boolean function requires \(2^{\Omega(N)}\) nodes
in any read-once branching program. Width five suffices with rank
exactly two at every nonempty prefix for every assignment.

These are parameterized graphs. The schedule, read positions, start,
forbidden state and probe address are common to all assignments, and
the map selected at each layer depends on its one named input bit.
The bound applies to read-once representations of the cut as a
function of those raw bits and the layer and state address.

## Two partitions of the same CNF

Let \(G\) be a cubic expander with \(n\) vertices. Replace each vertex
by a three-leaf star, giving one private port for each incident
edge. Replace each old edge by a matching edge between its two
ports. Call the resulting graph \(G^\star\). Give every edge of
\(G^\star\) a Boolean variable. Write \(a_i\) for a spoke of a star
and \(x_i\) for the matching edge incident to its port.

The target \(F\) is the monotone edge-cover CNF of \(G^\star\).
It has one clause at each vertex, asserting that one incident
edge is selected. The prefix checks the center and all ports of
one star at a time, with local test
\[
  (a_1\lor a_2\lor a_3)\land
  (a_1\lor x_1)\land(a_2\lor x_2)\land(a_3\lor x_3).
\]
The suffix instead groups the two port clauses of each matching
edge and treats each center clause separately.

Write a transition as its outputs in order. The prefix starts at
state \(2\) in \(0<1<2<3\), with \(0\) rejecting and absorbing.
Visit each spoke \(i\) of a star by reading \(x_i\) and then \(a_i\).
On \(x_i=0\), apply \(0111\), otherwise the identity.
On \(a_i=1\), apply \(0333\), otherwise \(0023\).
At the boundary between spokes, state \(2\) means no spoke has
yet been selected, and state \(3\) records a selected spoke.
If \(x_i=0\), the intermediate state \(1\) requires the next
\(a_i\) to be one. In that case the lost record of earlier selected
spokes is restored by the newly selected one. If \(a_i=0\), the
star fails and the machine enters \(0\). At the end of a star,
apply \(0002\), so only a successfully evaluated star with a
selected spoke returns to state \(2\).

For the suffix first describe states \(0<1<2\), where \(0\) is
again rejecting and absorbing, and \(1\) is the entry state of
each block. For a pair of ports belonging to the same matching
edge \(x\), check \((x\lor a)\land(x\lor b)\) as follows.
Read \(x\), applying \(022\) on one and the identity on zero.
Then read \(a,b\), applying \(002\) on zero and the identity on
one. If \(x=1\), state \(2\) survives both tests. Otherwise both
spokes must be one to preserve state \(1\). Close with \(011\)
to reset either live state to \(1\). For a center, read its three
spokes, applying \(022\) on one and the identity on zero.
Close with \(001\), which returns to \(1\) exactly when at least
one spoke was one. Thus the composed suffix program from state \(1\)
terminates in state \(1\) if \(F\) is true and \(0\) otherwise.
All tables in either program are nondecreasing.

## A common forced probe

Use the four-state prefix as stated. Translate the three-state
suffix to states \(1,2,3\), adding fixed state \(0\) below them.
Use final forbidden state \(1\) and probe state \(2\) at the
junction of the two halves. On \(F=1\), the initial run reaches
the probe and finishes in \(2\), so every coherent cut contains
the probe. On \(F=0\), the actual prefix trajectory reaches \(0\)
and stays there. A hypothetical run from the probe would end at
forbidden state \(1\), so no coherent cut can contain it.
The actual graph is safe in both cases.

A matching-edge variable is read at the two endpoint stars in
the prefix and the port-pair block in the suffix. A spoke variable
is read in its own star in the prefix and then in its port-pair
and center blocks in the suffix. Thus every bit is read exactly
three times. The prefix has \(7n\) layers. The suffix has four
layers per matching edge and four per center, for \(10n\) total.
There are \(3n+3n/2\) raw variables. In binary the descriptions
cost \(O(n\log n)\) bits for the explicit sequence of query
identifiers and tables.

For the rank-two variant, fix a new top state \(4\) throughout
and prepend the map \(22224\). It sends the original four states
to the original start \(2\), leaving \(4\) as the other image.
Every later map fixes \(4\) and sends the lower four states to
themselves as a set. Each nonempty prefix, including the full
word, therefore has exactly two distinct image states. The
leading layer is constant and adds no input occurrence.

## Exponential size for every cut

The primal graph of \(F\) is the line graph of \(G^\star\).
Contracting the stars exhibits \(G\) as a minor of \(G^\star\).
The treewidth of \(G\) is linear in \(n\) by the balanced-separator
property of bounded-degree expanders. For a decomposition of the
line graph, replacing each edge in each bag by its two endpoints
gives a decomposition of \(G^\star\) with at most twice the bag
size. For a vertex of \(G^\star\), its incident edges form a
clique in the line graph, so the union of the subtrees for those
edges is connected. Thus the primal treewidth is \(\Omega(n)\).

Clause arity is at most three and each variable occurs exactly
twice in \(F\). The unstructured DNNF lower bound for bounded-arity
and bounded-degree monotone CNFs gives \(2^{\Omega(n)}\) size for
every DNNF computing \(F\). A read-once branching program for a
cut restricts to one for \(F\) by fixing the probe address.
Each read-once query node translates to a decomposable decision
gate with constant size, since neither continuation can query
that node's variable. Thus its size is also \(2^{\Omega(n)}\).
The forced function itself has a linear-size unrestricted circuit.
[Amarilli, Capelli, Monet and Senellart, Corollary 8.5](https://pierre.senellart.com/publications/amarilli2019connecting.pdf#page=47)

Two occurrences per bit cannot produce this phenomenon at a fixed
probe on the full Boolean cube. The forward and backward canonical
cuts are both valid. If their probe value is forced, each variable
essential to that value has to occur on both sides. Pin all
inessential variables to constants. The suffix then queries each
remaining variable at most once, so its width-\(w\), length-\(L\)
run from the probe yields a read-once branching program with at
most \(wL+2\) nodes. The lower and upper bounds therefore meet at
the transition from two occurrences to three.

[StarPartitionFixedProbe.lean](StarPartitionFixedProbe.lean) checks the regrouping, the five-state tables, the safety and the forced probe, including exact rank two at every nonempty prefix. Expansion, treewidth and size transfer are proved in the text.
