# Universal rank of explicit guarded saturated shifts

The chain is $0,\ldots,N$, with $N$ represented in binary. An explicit list of $T$ letters gives for each slot a Boolean scope and a function $\delta_i(x)\in\{-1,0,1\}$. The corresponding transition is $u\mapsto\operatorname{clip}_{[0,N]}(u+\delta_i(x))$. The input to the verification problem is the list, with its local truth tables or guard descriptions, and a requested rank $R$. It asks whether the product has rank at least $R$ for every raw assignment $x$. An occurrence here means appearance in one letter's scope.

The boundary at two occurrences per raw bit is as follows.

- If every letter depends on at most two bits, universal rank is decidable in polynomial time.
- If each letter selects between two fixed shifts according to one affine parity over $\mathbb F_2$, universal rank is decidable in polynomial time even for arbitrary scope sizes.
- Already with shifts $U$ and identity only, universal rank is coNP-complete with arity at most three and guard degree at most two over both $\mathbb R$ and $\mathbb F_2$. Each raw bit occurs exactly twice. The letters split into two successive passes whose scopes are partitions of the raw bits. Hardness holds for every fixed requested rank $R\ge2$.

## Reducing rank to interval scores

For a fixed assignment let $s_0=0$ and $s_j=\sum_{i\le j}\delta_i(x)$. Subtracting $s_j$ from the current chain state transforms step $j$ into a clip to $[-s_j,N-s_j]$. When the span $D(x)=\max_j s_j-\min_j s_j$ is at most $N$, these intervals have common intersection, and successive clips equal clipping to that intersection. Its size is $N+1-D(x)$. When the span exceeds $N$, it first reaches $N$ at some step because it can grow by at most one. At that step the product is constant, and the rest of the word preserves rank one. Thus

$$
\operatorname{rank}(x)=N+1-\min(N,D(x)),\qquad
D(x)=\max_{0\le i\le j\le T}\left|\sum_{i<k\le j}\delta_k(x)\right|.
$$

For $2\le R\le N+1$, universal rank is equivalent to every interval score lying in $[-(N+1-R),N+1-R]$ on every assignment. Each counterexample supplies an assignment on the bits used in the explicit list. Evaluating the heights uses polynomial time even when the chain is exponentially wide. [Earlier common-interval argument](https://github.com/Fabnil/pequalnp-proofs/blob/c5cd29176ad9415a3f37fd86e50d7a8be444551a/research/ordered-shift-defect-barrier.md)

## Pair scopes and affine parity guards

For any prescribed interval, optimize its signed score in each direction. Unary scopes give an affine sum over the reals and can be optimized by choosing each bit independently, regardless of occurrences. With scopes of size at most two, combine contributions sharing a scope into one unary or pair potential. The simple interaction graph has maximum degree at most two when each bit occurs at most twice. For each path, dynamic programming stores the best prefix value given the last bit. For a cycle, fix its first bit in both ways and include the closing potential. Isolated variables and constant terms are immediate. Iterate over the $O(T^2)$ intervals and both signs.

For affine parity guards, write the interval's Boolean control bits as $y=A x+b$ over $\mathbb F_2$. The score is a sum of unary rewards of the $y$ coordinates. Each column of $A$ has at most two nonzero entries. A column of weight two supplies an edge of a graph on rows, a weight-one column anchors its row's component, and a zero column has no effect. In a connected component the edge columns span the even-weight subspace. The XOR of columns along a path is the vector with ones only at its endpoints, and the vectors between a fixed vertex and the other vertices generate the entire even-weight subspace. An anchored component instead spans its full cube. Translation by $b$ sets the parity required in each unanchored component. Choose the more profitable bit at each row, and if the component's parity fails, flip a cheapest row. Every admissible correction changes at least one row, so this is optimal. Use the corresponding minimum optimization for the opposite interval sign.

The factor graph explains why two occurrences alone do not give small width. For factors of scope size at most $a$, a width-$w$ tree decomposition of the graph on factors with edges for shared bits gives a decomposition of the primal graph with bags of size at most $a(w+1)$. Replace each factor in a bag by its scope. A variable appearing in two factors has a connected set of bags because the edge between its factors is covered. Standard maximization over these bags gives a $2^{O(a(w+1))}$ times polynomial algorithm for an interval. If the two passes use contiguous blocks in the same variable order, or in reverse orders, the factor graph has a path decomposition of width one. At each underlying variable position keep the active block of each pass. Arbitrary permutations can produce large-width factor graphs.

## Two passes of degree-two guards suffice for hardness

Take a graph $G$ of maximum degree three and a cut target $K$. For each incidence $(v,e)$ introduce one independent bit $z_{v,e}$. The first pass has one guard per vertex, selecting $U$ exactly when its incidence bits agree. The second has one guard per edge, selecting $U$ exactly when its two incidence bits disagree. Non-selected slots are identities. Each occurrence belongs to a single vertex block and a single edge block. Pad a vertex of degree one or two by repeating one of its existing bits within the same guard. Isolated vertices can be deleted. The three-input equality indicator is

$$
1-x-y-z+xy+yz+zx,
$$

and the two-input inequality indicator is $x+y-2xy$. Thus all guards have degree at most two over either field. [Lean indicator identity](ExplicitShiftCore.lean)

For every assignment to the incidence bits, round each vertex to the majority of its at most three incident bits, using either value in a tie. At a consistent vertex no incidence changes, and at an inconsistent vertex at most one changes. A disagreement across an edge can disappear only if at least one of its incidence bits changes. The gain in vertex consistency therefore covers the entire possible loss in edge disagreement. Conversely, copying any graph cut to its incidences gives all vertex points plus the cut size. The maximum number of up letters is exactly $|V(G)|+\operatorname{MaxCut}(G)$. [Lean local rounding and edge charges](ExplicitShiftCore.lean)

Put $K'=|V(G)|+K$ and choose $N=K'+R-2$ for the desired $R\ge2$. The score is the nonnegative count of up letters, so the product rank is at least $R$ exactly when the score is at most $K'-1$, including assignments for which the chain saturates. Universal rank holds exactly when $G$ has no cut of size at least $K$. The graph-to-list translation is linear in the incidence description, apart from ordinary binary address and index lengths. The source problem is NP-hard on graphs of maximum degree three. [Alimonti and Kann, Theorem 4.2](https://par.cse.nsysu.edu.tw/resource/paper/2016/160607/Some%20APX-completeness%20results%20for%20cubic%20graphs.pdf#page=10)

Hardness also holds with $U,D$ alone. Replace each guard slot by fixed $U$ followed by $U$ on success and $D$ on failure. Each pair gains two or zero. The word's minimum height is zero, and its maximum is either twice the score or twice the score plus one. Thus the threshold $2K'$ distinguishes whether the score is at least $K'$. Use $N=2K'+R-2$. The same two passes still partition the variable scopes, with extra constant slots.

This decision reduction concerns the universal quantifier over assignments. A specified assignment is still evaluated in polynomial time by a single walk. The model-specific reduction to the rank predicate, the factor graph algorithms, and the full incidence accounting are given above. Lean checks the local algebra and the rounding charge inequalities. [Lean source](ExplicitShiftCore.lean)
