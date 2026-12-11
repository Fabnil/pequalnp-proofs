# A common phase for independently forceable outputs

Let $H$ be a raw 2-CNF with disjoint queried XOR pairs. For a fixed phase $p$, write $H_p$ for $H$ with the corresponding equality or disequality on each pair. Let $A$ and $B_1,\ldots,B_m$ be sets of raw unit literals, and put $B=\bigcup_i B_i$. Suppose $H_p\land B$ is satisfiable at every phase. If each $H_p\land A\land B_i$ is unsatisfiable at some phase, there is one phase making all of them unsatisfiable simultaneously.

If $H_p\land A$ fails at some phase, that phase works. Otherwise the separate unit sets $A$ and $B$ are feasible at every phase. For a satisfiable 2-CNF an inconsistent set of units has a conflicting pair of units, allowing the same unit twice. This follows by forward closure and reverse complementation of implications. Consequently each individual obstruction has a path from a literal of $A$ to the complement of a literal of $B_i$.

Keep a collection of old such paths whose phase choices agree, and let $P$ be a new path from $a\in A$ to $\neg b$, with $b\in B$. If $P$ conflicts with the old collection, take the last switch edge of $P$ whose mode conflicts with any old path. Write $v$ for the edge's head and choose an old path $Q$ using its opposite mode. The suffix of $P$ starting at $v$ is compatible with the entire old collection. On the four literal ports of the conflicting pair, each mode matches across the two raw coordinates. Thus $Q$ visits $v$ or $\neg v$.

- If $Q$ visits $v$, prepend its initial segment to the suffix of $P$. The resulting path still starts in $A$ and ends at $\neg b$. It is compatible with every old path.
- If $Q$ visits $\neg v$, reverse and complement the suffix of $P$. Append the suffix of $Q$ after $\neg v$. This is a consistent path from $b$ to the complement of a literal in $B$. That contradicts feasibility of all $B$ units at every phase.

This augments the collection while leaving its old paths intact. Induction gives one compatible family of paths, and any phase extending their switch requirements gives every desired failure.

## Consequence for local routing gadgets

Consider a raw 2-CNF gadget whose queried pairs are internal, with one Boolean input $u$ and independent Boolean output terminals $v_1,\ldots,v_m$. Assume $u=0,v_1=\cdots=v_m=0$ has a lift at every internal phase. Every output implication $u\to v_i$ that holds at an individual phase can then hold at one common phase with all the other individually forceable implications.

Take the 2-CNF implication closure before projecting away output terminals. Let $H$ be the clauses on internal raw bits, let $A$ be the internal units at $u=1$, and let $B_i$ be the internal units at $v_i=0$. The projection onto the internals and $\{u,v_i\}$ is precisely the entailed clauses on those variables, by existential elimination in 2-CNF. If a terminal-only implicate already excludes $(u,v_i)=(1,0)$, that output implication holds at every phase. Otherwise excluding this terminal assignment at a phase means $H_p\land A\land B_i$ is unsatisfiable. The common off assignment makes $H_p\land\bigcup_i B_i$ satisfiable at every phase. Apply the theorem above.

In particular, two exact modes $u\to v$ and $u\to w$ cannot each occur if every mode projects to a relation containing all solutions of at least one of these two individual implications. The theorem forces a phase imposing both implications. Even arbitrarily many neutral modes do not permit a pure gadget of this form. This concerns independent terminals. A construction using additional correlations among terminals is outside this obstruction.

The Lean theorem `PairedImplicationPaths.Route.simultaneous_outputs` checks the compatible-path induction under the hypothesis that no phase-consistent path runs from a literal of $B$ to the complement of another. The reduction from unit infeasibility and the terminal projection corollary are text arguments.
