# A leaf condition that preserves unrestricted paired-XOR fullness

Suppose the raw clause graph is already a union of paths on at most three vertices. Replace each query on two raw degree-two vertices $x,y$ by the queries $(x,u)$ and $(v,y)$, with fresh raw vertices $u,v$ and raw equality $u=v$. For new phases $p_1=x\oplus u$ and $p_2=v\oplus y$, the induced old phase is $x\oplus y=p_1\oplus p_2$. A model at that old phase extends uniquely to $u,v$. Every old phase has an extension in the two new coordinates. Perform the substitution independently at each center-center query. The result has the same fullness status and every query touches a raw vertex of degree at most one. The equality is an isolated raw edge with two opposite implication clauses. If the input uses only positive-order implications, the enlarged formula still does. Both new raw vertices occur twice even though each has only one raw neighbor.

## A universal local substitution needs an exact mode of each parity

Consider a local gadget whose terminals are the old raw bits $x,y$. Let $R_p\subseteq\{0,1\}^2$ be the terminal relation projected from its raw models at internal phase $p$. A substitution that preserves fullness for every 2-CNF context must satisfy

$$
\bigl(S\cap E\ne\varnothing\ \land\ S\cap O\ne\varnothing\bigr)
\quad\Longleftrightarrow\quad
\forall p,\ S\cap R_p\ne\varnothing,
$$

where $E=\{00,11\}$ and $O=\{01,10\}$, and each $S\subseteq\{0,1\}^2$ is a possible raw context. All these contexts are 2-CNF-definable by one binary clause per excluded tuple. Test $S=\{e,o\}$ for every $e\in E,o\in O$. Each $R_p$ must contain all of $E$ or all of $O$, since otherwise one of those tests would miss it. Taking $S=E$ then forces some $R_p=O$. Taking $S=O$ forces some $R_p=E$.

Now suppose $x$ is untouched by the gadget's raw clauses and is queried with a fresh mate that appears in at most one raw clause, or in a fixed polarity throughout the gadget. At every phase the mate is a signed copy of $x$. After its substitution the gadget is unate in $x$. Projection over the remaining variables preserves that unateness. Neither $E$ nor $O$ is unate in either coordinate. Such a local gadget cannot preserve fullness in all contexts. The obstruction allows arbitrary circuitry on the other terminal and arbitrary extra queried pairs. It concerns a fixed interface and leaves global reductions possible.

## One literal occurrence gives a different problem

If every original queried pair has one raw coordinate occurring in at most one clause and its other coordinate occurs in at most two clauses, replacing the first by a signed copy of the second exposes at most one independently flippable occurrence per variable. Conversely, any binary-clause family with at most two fixed occurrences and one independently flippable occurrence per variable admits this form. Put the fixed occurrences on one raw coordinate and the optional occurrence on its mate, then split each clause $L\lor M$ into $L\lor a$ and $\neg b\lor M$ with a private queried pair $(a,b)$. Its even mode implements the clause and its odd mode deletes it. The raw graph is a union of paths on at most three vertices, with one clause per edge and no center-center query. The split also removes clauses that connect two bits of their own query pair. All query phases remain independent. Enabling all splits recovers every original completion, and all other new settings relax some clauses.

The same substitution shows that a degree-one vertex in the raw graph and a variable occurring in at most one clause yield different promises. The equality split gives unrestricted equivalence under the degree-only promise. The one-occurrence promise gives the independent-occurrence completion problem analyzed by the boundary-cycle argument.

Lean checks that every context-uniform family realizes both exact modes, and that a family of relations unate in the first terminal cannot be such a replacement. [LeafPortSubstitution.lean](LeafPortSubstitution.lean)
