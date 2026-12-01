# Exact support of coherent cuts in read-twice clause streams

Let a safe layered graph of state width \(m\) have start, edge and finish predicates presented as explicit CNF blocks. A state bit is indexed by its layer and position. Count its literal occurrences across the full path conjunction, including the two endpoint blocks. Assume that every bit occurs at most twice. The clauses may have arbitrary length.

For a layer \(i\), a set \(S_i\) supports a Boolean label \(c_i\) if any two states agreeing on \(S_i\) have the same label. A cut is coherent when it is true on starts, false on finishes, and propagates along each allowed edge.

## Contradiction trees

Make a multigraph with one vertex per clause occurrence. A variable occurring twice with opposite signs gives an edge between its two clauses. A variable with all occurrences of the same sign marks every vertex in which it appears. Assigning each such variable to its satisfying value meets every marked clause at once. View each remaining variable as orienting its edge toward the clause in which its literal is true. A loop represents a variable of both signs in one clause.

An unmarked tree component is unsatisfiable since it has one fewer edge than vertices. Every other component is satisfiable. In a component with a mark, choose a marked root and orient a spanning tree away from it. In a component with a cycle, orient the cycle cyclically and orient a spanning forest away from the cycle. Every unmarked vertex then has a true literal. An isolated empty clause is an unmarked tree with no edges. This is the orientation form of the degree-two SAT argument. [Tovey, §3](https://cedric.cnam.fr/~bentzc/INITREC/Files/CB11.pdf#page=4)

Write \(\mathcal T\) for the nonempty set of unmarked tree components. For \(T\in\mathcal T\), let \(K_i(T)\) be the bits whose edges in \(T\) connect a clause in the prefix through layer \(i\) to a clause in the remaining suffix. The prefix contains the start block and all transitions into layer \(i\) or earlier. Each crossing variable lies on layer \(i\), since the only blocks that can read it are the two blocks on either side of that interface.

## Exact simultaneous criterion

A coherent cut supported on \(S_i\) at every layer exists if and only if there is one \(T\in\mathcal T\) with \(K_i(T)\subseteq S_i\) for every layer.

For necessity, split each crossing variable omitted from its \(S_i\) into two fresh variables, one for each of its two clause occurrences. In the multigraph this deletes the corresponding edge and marks its two endpoints. If a tree has at least one edge deleted, every component left inside it contains a newly marked endpoint. A previously satisfiable component stays satisfiable because each split relaxes a shared-variable condition. Thus if the stated inclusion fails for every tree, the split path conjunction is satisfiable.

A model of that split conjunction supplies local state values to each original block. At a common interface, the values supplied by its two blocks agree on \(S_i\), since no split touches a variable of \(S_i\). The two evaluations of the cut label at that interface therefore agree. Starting from a satisfying assignment to the start block, propagate the cut along the satisfying transitions. The finish block is satisfied as well, contradicting its required false label. This proves necessity. [Interface abstraction in Lean](./CutInterfaceAbstraction.lean)

For sufficiency, keep only the clauses of the chosen \(T\). Project that tree's prefix at layer \(i\) onto its crossing variables \(K_i(T)\). Since the omitted coordinates do not appear on both sides of the relevant interface, a satisfying prefix witness can be joined to the next transition with its current local values. The resulting prefix witness agrees with that transition's target on the next interface. The same joining at the finish block would satisfy the full tree, which is impossible. The prefix projections form a coherent cut also for the original blocks, which imply the blocks restricted to \(T\). [General overlap projection in Lean](./OverlapCut.lean)

This projection has a simple form. For each connected component of the prefix forest, make one clause of the crossing literals at its vertices. A component needs at least one true crossing literal since its internal edges are one fewer than its vertices. Such a literal also suffices. Root the component at an endpoint of a crossing edge with true prefix literal and orient each internal edge away from the root. Each crossing bit belongs to just one such clause. An empty prefix gives a true label. If the full tree is in the prefix the label is false. Otherwise the CNF is read-once and contains exactly \(|K_i(T)|\) literals.

It follows that the minimum possible maximum number of supported input bits is
\[
\min_{T\in\mathcal T}\max_i |K_i(T)|.
\]
The same criterion gives the optimum for any nondecreasing cost of the vector of support sizes. Counting only fan-in-two AND and OR gates, with signed input literals available as wires, the optimum maximum budget is
\[
\min_{T\in\mathcal T}\max_i \bigl(|K_i(T)|-1\bigr)_+.
\]
For the upper bound, join the literals and clauses of the read-once CNF. For the lower bound, an output cone with \(b\) binary gates reads at most \(b+1\) independent input variables. Each unary gate has one incoming edge and contributes no surplus, and the underlying output cone is connected. The exact binary budget counts constant outputs as zero binary gates. Ordinary circuits can compute each needed negative literal with one NOT and count a constant output as one gate.

## Fixed-layer separation and the four-transition example

At one specified layer \(i\), the prefix-reachable and suffix-reaching states have disjoint projections to \(S\) exactly when some tree has \(K_i(T)\subseteq S\). Indeed, split only variables crossing that layer which lie outside \(S\). A model of the split conjunction is a pair of reachability witnesses that agree on \(S\). For this fixed-layer problem the minimum support size is \(\min_T |K_i(T)|\). The simultaneous criterion requires a common tree across all layers.

For every \(m\ge 1\), take the contradictory chain
\[
x_1,\quad (\neg x_1\vee x_2),\quad \ldots,\quad
(\neg x_{m-1}\vee x_m),\quad \neg x_m.
\]
Put alternating clauses of the chain into two consecutive transition blocks, with all \(x_j\) on their common middle layer. Repeat with a disjoint chain across the third and fourth transitions. Start and finish are identically true. Both chains are unmarked trees, and a chain crosses only its own middle layer, with all \(m\) variables there.

At the first two layers the full second chain lies in the suffix. At all subsequent layers the full first chain lies in the prefix. An independent separator for each layer can therefore be constant. Any coherent cut must nevertheless retain the full crossing set of one chain. Its worst layer needs \(m\) input bits and \(m-1\) binary gates. The signed read-once CNF for one chosen chain attains these budgets.
