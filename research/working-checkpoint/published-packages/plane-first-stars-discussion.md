For a $C_4$-free graph, take the raw OR-only reachability sets $A_g,B_g$ of each AND gate's two operands. When these sets are nonempty, disjoint, and $A_g\times B_g$ consists of edges, they give a star. Let $H$ be the union of those stars, and let $w$ count all raw-reachable operand positions of the remaining ANDs. For a normalized $s$-gate circuit on $n$ nonisolated vertices, correctness on inputs of weight at most two implies

$$
s\ge |E(H)|+\tau(H)-1+\max\{w,\ n-|V(H)|\}.
$$

Here $V(H)$ counts vertices touched by the stars. The proof transposes ORs, maps admissible star operands to center and leaf labels, and counts the unions lost when the other positions are erased. Distinct raw projected supports intersect in at most one label. This also gives the optimum $|E|+\tau-1$ whenever the admissible first stars cover the graph, even with later AND activations on negative tests. [Proof](https://github.com/Fabnil/pequalnp-proofs/blob/a7dc482d74254cd719f09991d2adb083b85887e6/research/crown-bounds/first-star-cover.md)

For L-meta-9737, any 58-gate circuit must leave at least three edges outside these stars. If a minimum circuit leaves exactly three, $H$ is spanning and one exceptional AND must fire first on all three edges and already fire on a singleton input via raw OR paths. The graph has four edge-disjoint 12-edge matchings, so removing any three edges keeps a 12-edge matching. Lean verifies this robust cover property and the 59-gate upper construction. [Desk row](https://pequalnp.com/desk/row?gap=L-meta-9737) · [Lean certificate](https://github.com/Fabnil/pequalnp-proofs/blob/a7dc482d74254cd719f09991d2adb083b85887e6/research/crown-bounds/PlaneRobustCover.lean)
