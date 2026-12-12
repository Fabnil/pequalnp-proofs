# The address order of a letter OBDD controls cut complexity

Consider a safe layered graph with \(m\) states, one designated start
and a set of forbidden terminal states. Its transitions can be
arbitrary total maps. The description gives the length \(L\) in binary
and a finite-output OBDD for the transition at an \(a\)-bit index.
Use a separate terminal address when \(L=2^a\).

**Most significant digit first.** A letter OBDD with \(S\) nodes
after completing skipped levels gives a cut OBDD with
\(O(mS+m\log(m+1))\) nodes in the same address order.
An uncompleted \(s\)-node OBDD gives \(S=O(as+1)\).
The bound applies also to the trajectory as a finite-valued output,
without the final comparison. All tables can be computed in
polynomial time from the diagram and the explicit transitions.

**Least significant digit first.** A linear-size letter OBDD can
define a family in which every cut needs exponential DNNF size,
hence exponential OBDD size in every order. Three states suffice.
A four-state construction with polynomial-size letter OBDDs
forces the complement of any polynomially verifiable language,
with one graph per input length.
[Lower bounds and exact address layouts](cheap-letter-hard-cut.md)

For ordinary circuits, three states still admit a polynomial
cut with one advised address threshold. Four states can force
every language in \(\Delta_2^P\) with the same cheap letter model.
[Ordinary circuit bounds and uniformity](cheap-letter-ordinary-cuts.md)

## Computing interval products once

In a completed diagram, a node with \(k\) variables unread
expands to a word of length \(2^k\) in numerical order.
Its left child's word precedes its right child's word.
The order matters because testing a less significant digit
first gives interleaved positions instead.

Write \(P(v)\) for a node's product. An output node stores
one letter. For an internal node with children \(v_0,v_1\),
use \(P(v)=P(v_1)\circ P(v_0)\).
Compute each \(m\)-entry table starting with the last level.
Each entry at an internal node takes two table lookups,
so preprocessing takes \(O(mS)\) table operations.

To query the layer at address \(t\), start at the root with
the designated starting state. At each zero bit, keep the
state and turn left. At each one bit, apply \(P(v_0)\) and
turn right. The skipped left siblings partition the prefix
of length \(t\) in order. The state at the leaf is therefore
the actual state before transition \(t\).

Pair each diagram node with the accumulated state. After
reading the address, compare that state with the queried state.
The equality tests for all states cost \(O(m\log(m+1))\) nodes.
This constructs the least coherent cut. Its terminal state
is allowed by safety. The prefix at an in-range layer
never reads transitions beyond the specified horizon.
A separate terminal bit and the precomputed global product
suffice when \(L=2^a\).
[Lean proof of the prefix computation and least cut](ChronologicalOBDD.lean)

A point-transition OBDD that reads the address before the
state also suffices. Each residual program on the state
bits denotes one complete transition. Evaluate each
distinct residual on the \(m\) states to obtain its table.

## A quantitative boundary for reverse order

Suppose the completed reverse-order diagram has width \(w\)
and uses an alphabet of \(k\) distinct transition maps. Fixing
the high digits fixes a suffix of the original program.
Store the resulting map from all nodes of the remaining
frontier to output letters. There are at most \(k^w\) such
maps at any level. Fixing the next lower digit precomposes
the stored map with that digit's transition to the old frontier.
After all digits the answer is the value at the original root.

This gives a chronological letter OBDD with at most
\(O((a+1)k^w)\) nodes and then a cut with
\(O(m(a+1)k^w+m\log(m+1))\) nodes. For fixed \(k\),
logarithmic width of the completed reverse-order OBDD
therefore suffices for a polynomial cut OBDD. The expander
example has completed reverse-order width \(O(n)\). Thus
exponential dependence on width can be necessary for fixed
\(m,k\).

## Relation to previous results

Finite-state transduction preserves automatic sequences,
including running products over finite monoids. Here the
input is a finite, possibly nonuniform, levelled OBDD.
The interval construction gives a direct size bound, allows
the state space to grow, and preserves the chronological
variable order. The opposite-order example uses a finite
family of increasing diagram widths and forces the lower
bound for each cut.
[Shallit and Zavyalov, Sections 1 and 4](https://arxiv.org/html/2303.15203v2)

The [one-letter greatest cut at constant rank](rank-r-track-dichotomy.md)
uses the current letter and the persistence of track ordinals.
The prefix construction above uses precomputed interval
products and applies at arbitrary ranks.
