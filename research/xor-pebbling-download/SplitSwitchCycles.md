# Contradictory cycles in paired-XOR implication graphs

Let \(F\) be a raw 2-CNF on paired variables. A literal \(u\) has complement \(\bar u\). The two phases of a pair give the two opposite perfect matchings of its four raw literals, viewed as a \(K_{2,2}\) between coordinates. A fixed phase adds its matching edges as bidirectional implication arcs. A clause arc and a switch arc may have the same endpoints. They retain their separate types.

## Exact cycle and the split graph

A missing phase exists exactly when the union of the clause arcs and both switch matchings contains a simple directed cycle visiting complementary raw literals with no consecutive switch arcs. In one direction, apply the simple contradictory-cycle theorem to the implication graph at a missing phase. Two consecutive switches of one matching would immediately return to the same raw literal. In a simple cycle that could only be the whole two-arc cycle, which has no complementary literals. In the other direction, two switch edges of opposite phases at a pair share a raw endpoint. In a simple directed cycle their arcs could meet there only as consecutive incoming and outgoing switches. Therefore every pair has a consistent phase on the cycle. The remaining phases can be set arbitrarily. [Abbasizanjani and Kullmann, Theorem 9.16](https://arxiv.org/pdf/2003.03639#page=62)

For the split graph, replace each raw literal \(u\) by \(u_{\rm in},u_{\rm out}\). Use the connector \(u_{\rm in}\to u_{\rm out}\), a base arc \(u_{\rm out}\to v_{\rm in}\) for each clause implication, and a switch arc \(u_{\rm in}\to v_{\rm out}\) for each available matching arc. The skew involution exchanges \(u_{\rm in}\) with \(\bar u_{\rm out}\). A projected walk has no consecutive switches, since an arrival at an out-state must leave on a base arc. A simple split cycle may nevertheless repeat a raw literal by using its two states apart from each other.

## An exact parameterized algorithm

In a strongly connected component that contains a pair of skew mates, mark a block if the component contains switch arcs

\[
u_{\rm in}\to v_{\rm out},\qquad v_{\rm in}\to w_{\rm out}
\]

of opposite phases of that block. Let \(k\) be the maximum number of marked blocks in any such component of the initial split graph, and take \(k=0\) when there are none. Missing-phase existence is decidable in \(2^{O(k)}N\) time for explicit graph size \(N\).

If a component has no mark, it certifies a missing phase. A component containing mates is invariant under the skew involution. It contains a simple directed cycle visiting mates by the same contradictory-cycle theorem, viewing a skew graph as a 2-CNF implication graph. Two opposite-phase switches on that cycle share a raw endpoint. If they shared a source, the same in-state would have two outgoing cycle arcs. If they shared a sink, the same out-state would have two incoming cycle arcs. Thus one would have to enter the out-state of a raw literal and the other leave its in-state. That would mark the block. The cycle therefore has consistent phases and projects to a contradictory closed walk at those phases. Raw repeats with consistent phases cause no problem for this implication.

Otherwise choose a marked block in the component and branch on its two phases. For each branch delete the switch arcs of the other phase and recurse on the resulting components that contain mates. All witnesses are confined to such components. Deletion only shrinks components and removes marks. In each descendant the block chosen on that branch can no longer be marked. The depth is at most \(k\). At any branch the component computations have disjoint vertex sets. A switch block has a constant number of arcs, so assigning the marks from the component labels takes linear time per branch. Choices in an accepting branch extend to a missing phase. An explicit word is obtained by fixing the remaining phases one by one and reusing the decision test. Each call keeps a value for which a missing phase still exists. Conversely, any missing phase follows one consistent branch and its contradictory cycle survives every deletion on that branch.

## Regular contradictory cycles are NP-complete with one active pair

A regular closed trail uses no arc twice and does not use a skew pair of arcs. The decision problem asks whether the split graph contains such a trail visiting some pair of mate states. It is NP-complete even when all but one queried pair contain an unused dummy. The same holds if the witness must be a simple cycle, and the reduction also works if the even matching is prescribed at the one active pair. These are witness restrictions. Missing-phase existence with one active pair itself requires at most two ordinary 2-SAT tests. Unconstrained regular reachability and minimum-mean regular cycles are different problems. [Goldberg and Karzanov, *Path Problems in Skew-Symmetric Graphs*](https://doi.org/10.1007/BF01261321), [Karzanov, *Minimum Mean Cycle Problem*](https://arxiv.org/abs/math/0608443)

Start with the directed two-vertex-disjoint paths problem for distinct pairs \((s_1,t_1),(s_2,t_2)\). Split each vertex into an entrance and exit with a private arc from entrance to exit. Replace old edges by exit-to-entrance arcs. Write \(s_i\) for the entrance of the original source, and \(t_i\) for the exit of the original target. Any route through an old vertex, including either terminal, uses its private arc. Consequently two routes in the split network represent disjoint original routes precisely when they have no private arc in common. [Fortune, Hopcroft and Wyllie, *The Directed Subgraph Homeomorphism Problem*](https://doi.org/10.1016/0304-3975(80)90009-2)

Make one raw variable per split network vertex. Its positive literal is in the forward copy \(G^+\), and its negative literal is in the reverse copy \(G^-\), with arc reversal under complementation. Introduce two more variables with positive literals \(r,q\) and pair them. Pair every network variable with a private unused dummy. Add the following base arcs and their skew mates:

\[
 q\to s_1^+,qquad t_1^+\to\bar r,\qquad
 \bar r\to s_2^+,qquad t_2^+\to r.
\]

All base arcs can be realized exactly by raw 2-clauses. For a specified \(u\to v\), insert \(\bar u\lor v\), which also inserts its mate. The entire construction has linear size.

If the two desired routes are vertex-disjoint, take the first in \(G^+\) and then the second in \(G^+\). At \(r_{\rm in}\) use the even switch to \(q_{\rm out}\) before entering the first route. At \(\bar r\) use the connector before entering the second. This is a simple split cycle visiting \(r_{\rm in}\) and \(\bar r_{\rm out}\). All internal base and connector arcs are in the forward copy, whose mates are in the reverse copy. The cycle uses only the connector at \(\bar r\) among the portal connectors and uses just one switch. Hence it is regular.

Conversely, consider any regular contradictory closed trail. At a dummy there is no incoming base arc to its in-state and no outgoing base arc from its out-state, so no dummy state occurs on a closed trail. Visiting a network vertex in either copy forces use of its private base arc. Visiting a mate state of that vertex would force the mate of this arc, which regularity forbids. The only possible state of \(q\) on a closed trail is \(q_{\rm out}\), which exits to \(s_1^+\). The only possible state of \(\bar q\) is \(\bar q_{\rm in}\), which is entered from \(s_1^-\). Using both would use the private arc of \(s_1\) in both copies. Thus the trail's complementary pair must be at \(r,\bar r\).

Between visits to those portals a trail uses exactly one network copy, possibly with a switch at the \(q\)-end. In the forward copy the entry switches can only lead from \(r\) or \(\bar r\) through \(q\) to \(s_1^+\). In the reverse copy an exit through \(\bar q\) can only come from \(s_1^-\). There is no two-switch passage across the portals, since a switch arrival is at an out-state with only a base exit. Discard same-portal connector steps and select consecutive-portal segments in each direction. A segment from \(r\) to \(\bar r\) represents an \(s_1\)-to-\(t_1\) route, either traced forward or traced reversed in the mate copy. A segment from \(\bar r\) to \(r\) represents either an \(s_2\)-to-\(t_2\) route or an \(s_1\)-to-\(t_2\) route through the odd switch. The last case would repeat the private arc of \(s_1\) if the copies agree, or use both mates of that arc if the copies differ. It is impossible on a regular trail. The same private-arc tests show the two desired routes cannot share any original vertex. Erasing loops from their projected routes gives the disjoint paths. If the matching is prescribed even, the odd-switch case is absent altogether. A certificate consists of a list of at most the number of arcs in the split graph, giving membership in NP.

For the analogous problem in an arbitrary skew digraph one may omit \(q,\bar q\) and send the first portal entry directly from \(r\) to \(s_1^+\). The disjointness argument is unchanged. The extra pair above is what permits regularity while bypassing one portal connector in the split graph.

## Small false positives

The plain split-SCC test has a false positive on two blocks and three clauses

\[
(\bar a_0\lor\bar b_0),\quad (a_0\lor b_0),\quad (\bar a_1\lor\bar b_1).
\]

Take \(b_0=\bar a_0\) and select \(a_0\) to avoid \(a_1=b_1=1\) at the chosen phases. This is possible at every phase, and each raw pair has all four marginal values. The following is the projection of a simple contradictory split cycle, with \(S\) marking a switch:

\[
\bar a_0\to b_0\xrightarrow{S} b_1\to\bar a_1\xrightarrow{S}a_0
\to\bar b_0\to a_0\xrightarrow{S}a_1\to\bar b_1\xrightarrow{S}b_0\to\bar a_0.
\]

This repeats \(a_0,b_0\) in opposite split states. Three cross-block clauses are minimal for any such false positive without intrablock clauses. With at most two clause edges in the quotient, their support is a forest or two parallel edges. A nonempty closed walk in a forest must immediately reverse an edge at some quotient vertex. Its two base traversals would require opposite literals on the same raw coordinate with at most one intervening switch, which is impossible. With two parallel edges the physical edges must alternate. Each round uses the same two fixed turns and can visit at most two raw literals of different coordinates at each block. So there is no complementary pair on that walk.

Raw SCC contraction does not suffice. A full instance with base digraph acyclic and distinct signed raw occurrences uses the clauses

\[
(\bar a_0\lor\bar b_0),\ (a_0\lor\bar c_0),\ (\bar a_1\lor\bar b_1),\ (b_1\lor\bar c_1).
\]

Its raw components are paths on three vertices. If \(p_c=0\), take \(c_0=c_1=0\), leaving only two binary clauses on the other pair orientations. If \(p_c=1\), use \(c_0=0,a_1=0,b_1=1\) except at \((p_a,p_b)=(1,0)\). In that exceptional case take \(c_0=a_0=1,b_0=0\). The relaxed cycle projects to

\[
\bar a_0\to\bar c_0\xrightarrow{S}c_1\to b_1\to\bar a_1\xrightarrow{S}a_0
\to\bar b_0\xrightarrow{S}\bar b_1\to\bar c_1\xrightarrow{S}c_0\to a_0
\xrightarrow{S}a_1\to\bar b_1\xrightarrow{S}b_0\to\bar a_0.
\]

The split cycle repeats only the raw literals \(a_0,\bar b_1\), in different states. At such a repeat the two used switches require conflicting phases.

Even arc regularity is insufficient for soundness of the split relaxation. The five clauses

\[
(\bar a_1\lor\bar b_1),\ (b_0\lor\bar c_0),\ (a_0\lor c_0),\
(a_0\lor\bar c_1),\ (a_1\lor\bar c_1)
\]

have full image. Use \(a_0=1,c_0=0,b_1=0\) except at \(p_a=p_c=1\), when \(a_0=c_0=b_0=1\) works. The following split cycle is regular, uses each base clause once, yet has conflicting switches at the repeated raw literals:

\[
\bar a_0\to c_0\xrightarrow{S}c_1\to a_0\xrightarrow{S}\bar a_1\to\bar c_1
\xrightarrow{S}c_0\to b_0\xrightarrow{S}b_1\to\bar a_1\xrightarrow{S}\bar a_0.
\]

Its base implication graph is acyclic. The raw clause graph is a path of length five. One can additionally subdivide each original clause \(L\lor M\) by the two clauses \(L\lor u\), \(M\lor v\) on a fresh pair \((u,v)\). Even phase drops the condition on \(L,M\), and odd phase projects to \(L\lor M\), preserving fullness. Replace each used base arrow with its two base arrows and a single odd switch. Each original clause was used once, so this preserves regularity of the spurious split cycle. The raw components then have at most three vertices.

There is a useful local boundary on this last obstruction. If each signed raw literal occurs at most once, a no-consecutive-switch walk using at most one base arc per clause has consistent phases. For opposite-phase switches sharing a source or sink, their adjacent base arrivals or departures require the very same signed incidence and would repeat a clause. If the shared raw literal is an arrival for one switch and a departure for the other, their other endpoints are complementary. The base arrival at one and the base departure from its complement require the very same signed incidence. They must be mate arcs of its unique clause, again violating the assumption. Thus the repeated signed occurrences in the regular false positive matter.

A local perfect-matching gadget cannot impose both the single-visit rule and the ban on two switches. Its four terminals would represent incoming and outgoing base or switch arcs, denoted $I_B,I_S,O_B,O_S$. The allowed terminal-use sets would be empty or one of $\{I_B,O_B\}$, $\{I_B,O_S\}$, $\{I_S,O_B\}$. Starting with $\{I_B,O_S\}$ and comparing to $\{I_S,O_B\}$, toggling $I_S$ cannot be repaired by toggling any one other differing terminal. This violates symmetric exchange. Every relation given by deleting chosen matching terminals and requiring a perfect matching is an even delta-matroid, so such a local gadget cannot implement the relation. [Kazda, Kolmogorov and Rolínek, Definition 18](https://arxiv.org/pdf/1602.03124#page=8)

Lean checks involutivity of the local switch and the mixed-chain property of opposite choices. The graph algorithms, completeness arguments, and reductions are proved in the text. [SwitchMatchingConflict.lean](SwitchMatchingConflict.lean)
