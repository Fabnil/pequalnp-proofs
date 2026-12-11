# Detecting and counting parity losses at bounded treewidth

Let $C$ be a retained width-three configuration of an explicit two-bit XOR pebbling formula, reachable by resolution and erasure before the first download of $A=a_0\lor a_1$ at a source $a$ that reaches the sink. The interaction graph has a vertex for each two-bit block other than $a$. It joins two vertices if a retained clause mentions both blocks. Let $t$ be its treewidth and $L$ the explicit input length.

**Theorem.** One can detect and exhibit a parity in $\operatorname{Ext}(C)\setminus\operatorname{Ext}(C\cup\{A\})$ deterministically in $2^{O(t+1)}L^{O(1)}$ time. One can count these parities exactly in $2^{O((t+1)\log(t+2))}L^{O(1)}$ time. Both bounds allow holes in the old image and arbitrary preparation width. A width-$t$ decomposition suffices. Without one, try successive values of $k$ in Korhonen's algorithm until it finds a decomposition of width at most $2k+1$. [Treewidth approximation](https://arxiv.org/abs/2104.07463)

The counting bound holds more generally for local phase tests. Each block carries one counted Boolean bit and one uncounted Boolean bit. A clause description, local to a bag, produces a binary clause, a unit, a tautology, or an empty clause by inspecting the counted bits in that bag. The algorithm counts assignments of the counted bits for which the resulting 2-CNF is satisfiable. It also counts assignments satisfying any fixed number of these tests with independent uncounted bits and the same counted bits. This includes the paired-XOR image of a 2-CNF. General projected model counting at bounded primal treewidth permits a doubly exponential dependence on the width. The local reduction to 2-SAT permits a different bound here. [Fichte, Hecher, Morak, Thier and Woltran](https://arxiv.org/abs/2305.19212)

Under ETH the decision bound excludes $2^{o(t)}L^{O(1)}$ and the exact counting bound excludes $2^{o(t\log t)}L^{O(1)}$. Both lower bounds hold with a full old image and a width-six preparation. The counting lower bound holds with just one common guard and is stronger than a bound for any one method of joining tables. On $k$ boundary blocks the matrix of common orientations of 2-CNF relations has rank $2^{\Theta(k\log(k+1))}$ over every field.

## Two phase tests

Only parities with $p_a=0$ can be lost. For such a parity substitute $v_1=v_0\oplus p_v$ and fix the raw pair at $a$ to $cc$, for each $c\in\{0,1\}$. Write $F_c(p)$ for the resulting formulas. The reference subcube from [RetainedWidth.md](RetainedWidth.md) implies that every retained clause either has a reference-true literal at $a$ or contains a reference-complementary pair on one other block. Normalization therefore leaves clauses of width at most two. The data blocks of each retained clause lie in one bag. An empty clause can result only from a clause with no data literal, since each data literal remains a literal after substitution.

A parity is lost precisely when $F_0(p)$ is satisfiable and $F_1(p)$ is unsatisfiable. Its count is

$$
\#\{p:F_0(p)\text{ is satisfiable}\}
-\#\{p:F_0(p)\text{ and }F_1(p)\text{ are satisfiable}\}.
$$

The two tests in the intersection may use different raw assignments. Isolated blocks contribute free parity bits.

## Detecting a loss

If all normalized clauses are nonempty, unsatisfiability of $F_1(p)$ is equivalent to the presence of paths $r\leadsto\bar r$ and $\bar r\leadsto r$ for some literal $r$. Try each choice of $r$. For either path select an arc set with out- and in-degrees $(1,0)$ at the start, $(0,1)$ at the end, and $(0,0)$ or $(1,1)$ at other vertices. If the end were absent from the vertices reachable from the start in the selected arc set, their total out-degree minus in-degree would be one. No selected arc leaves that set, so the same sum is at most zero. Conversely a simple path gives the required degrees.

A bag stores its parity bits, the first bits of a chosen $F_0$ lift, and the in- and out-degree bits of each sign of a block in each of the two selected arc sets. At a bag containing a retained clause, check it in phase zero and offer each of its phase-one arcs to both path certificates. At a join agree on the parity and first bits, and add degree bits, rejecting overflow. At a forget step check the final degree requirements. There are at most ten bits per block. Traceback returns a lost parity. If phase one contains an empty clause, the test just asks for a phase-zero lift. An empty phase-zero clause makes loss impossible.

## A signed certificate for one fixed phase

For a fixed counted word consider one resulting implication digraph $G$. Every arc $u\to v$ has the dual arc $\bar v\to\bar u$. Cases with an empty clause contribute zero to the projected count. Give each literal a height $h(u)\in(-1,1)$ with $h(\bar u)=-h(u)$ and $h(u)\le h(v)$ on arcs. The arcs joining equal heights are the equality arcs. In each of their weak components designate one root. In each direction of traversal use a rank zero at that root and a rank in $(0,1)$ elsewhere. Require every nonroot to have an equality arc to a strictly lower rank in the indicated direction. In the reverse direction this is an incoming equality arc from a lower rank.

The two rank systems force each equality component to be strongly connected. Monotonicity makes heights constant on each SCC. Hence accepted equality components are exactly the SCCs, and all intercomponent arcs strictly increase height. Exclude every component containing a literal and its mate.

If $G$ is satisfiable, its SCCs form $q$ distinct mate pairs. The feasible height region is a nonempty open convex set of dimension $q$. Take any strictly increasing numbering $s$ on the condensation DAG. Set $h(C)$ proportional to $s(C)-s(\bar C)$ with positive normalization into $(-1,1)$. An intercomponent arc and its dual give both strict inequalities used in the difference. This proves nonemptiness. There is one free real coordinate per SCC pair before imposing the strict inequalities. Unrelated SCCs may have the same height.

A height cell specifies signs, zeros and the weak order of the positive magnitudes. It has sign $(-1)^d$ for $d$ different positive magnitudes. The height-cell sum is $(-1)^q$. Indeed, cutting a relatively open convex cell along a hyperplane through its relative interior replaces a $d$-dimensional cell by two of dimension $d$ and one of dimension $d-1$, preserving the sum. Apply the cuts comparing height signs and magnitudes.

For one rank direction each order cell has sign $(-1)^d$ for $d$ positive levels. Start with all roots at rank zero. From the currently placed set $U$, the next level is any nonempty subset of the unplaced vertices with an arc to $U$ in the indicated direction. Its frontier $B(U)$ stays nonempty until all vertices have been placed, by reachability to the roots. Induction on the number $m$ of unplaced vertices gives the sum

$$
-\sum_{\varnothing\ne S\subseteq B(U)}(-1)^{m-|S|}=(-1)^m .
$$

The sums for the two directions multiply to one. Multiply by $(-1)$ per pair of SCCs to cancel the height sign. Once roots are chosen canonically, each satisfiable fixed phase contributes exactly one. An unsatisfiable phase has no accepted certificate.

## Computing the signed sum

Use an empty-root nice tree decomposition. Keep both signs of each orientation variable together, and process both dual arcs of a normalized clause at the same node. The state for one implication graph records the following data in addition to the counted bits.

- Each visible literal's root bit and two flags for whether its strict rank descent has been witnessed by a processed arc.
- The partition of the visible literals by weak connectivity in the processed equality arcs. Paths in that graph may pass through forgotten literals.
- The weak orders of positive height magnitudes and of positive ranks in the two directions, including height signs and the status of all zeros. A complementary pair has a single signed height up to negation.

Each root bit fixes its two ranks to zero. A clause step checks monotonicity, merges equality components and sets descent flags. At a join take the transitive closure of the union of the partitions and OR the flags. Reject a class containing both signs of a block. The processed equality graph is closed under taking duals. Every self-dual component touching a bag therefore contains both signs of a visible literal.

At forget require both flags for a nonroot. A vertex is a root precisely when it is the last visible vertex of a disappearing component. Apply a fixed order within the two literals of the block for this root test. A connected component meets a connected subtree of bags and thus has a unique highest bag. Its closure is the unique final forget event, even when it meets both sides of a join. No later clause can add an edge to a closed component. For connectivity and signing, forget both signs together. All disappearing components come in mate pairs because both visibility and the equality arcs respect duality. Multiply by $(-1)$ per disappearing pair.

For the real-label orders the bag entry is the signed sum over cells of labels below that bag, conditional on the visible levels. A positive level contributes a minus sign when it has no visible representative. Closed-component signs are included separately. The transitions use three identities.

- At forget multiply by $(-1)$ for each positive level that ceases to be visible. For heights this is a magnitude, so two opposite heights contribute one factor.
- At introduce, suppose a new visible level is between two previously visible levels, or in an exterior gap. If there are $r$ hidden levels in the gap, it can sit in $r+1$ positions or tie one of the $r$ levels. The weighted sum is $(r+1)(-1)^r+r(-1)^{r-1}=(-1)^r$ for $r>0$, and is one for $r=0$. Thus copy the child's entry to each prescribed extension of the bag order. A tie to an already visible level or to zero has one position. Repeat the rule for each new level.
- At join the hidden levels of both sides in each gap can interleave or tie. If the two lists have lengths $i,j$, a merged level advances one list or both. With a minus sign per merged level the sum satisfies $D(i,j)=-D(i-1,j)-D(i,j-1)-D(i-1,j-1)$ for positive $i,j$. Boundary values are $(-1)^i$ and $(-1)^j$. The solution is $D(i,j)=(-1)^{i+j}$. Thus compatible table entries multiply. There is no clause between the two interiors that could distinguish these interleavings.

The empty-root value is the full signed sum. For the intersection of the two phase tests, store the states of both graphs and share the counted bits. At fixed counted bits the signed certificate sums multiply. Each bag has $O(t+1)$ labels and literals and therefore at most $2^{O((t+1)\log(t+2))}$ states. Processing pairs of states preserves this exponent. Integers have polynomial bit length, since the unsigned number of discrete choices and order cells over the entire input is at most $2^{O(L\log(L+1))}$.

## Boundary rank

On $k$ ordinary Boolean boundary variables let $M(R,S)=1[R\cap S\ne\varnothing]$, where $R,S$ range over the relations definable by 2-CNF. For each permutation $\pi$ use the chain $R_\pi$ given by $x_{\pi(1)}\le\cdots\le x_{\pi(k)}$. Its $k+1$ threshold assignments determine the permutation. Every subset $S\subseteq R_\pi$ is 2-CNF definable. For a removed interior threshold equate the neighboring coordinates at that threshold. For a removed all-zero or all-one threshold use the corresponding endpoint unit.

For each $\sigma$ apply to the columns the linear combination over $S\subseteq R_\sigma$ with coefficient $(-1)^{|S|+1}$. On row $R_\sigma$ the value is one by the alternating subset sum. For a different row choose $w\in R_\sigma\setminus R_\pi$. Toggling membership of $w$ pairs terms of equal value and opposite weights. This constructs the $k!$-dimensional identity from the permutation rows over every field. For the upper bound, use the signed order table on each side with the same boundary bag. Join and forget the bag. This expresses $M(R,S)$ as a fixed bilinear form of vectors of dimension $2^{O(k\log(k+1))}$, over any field.

Both sides of the lower bound can be implemented in one pure guarded instance of polynomial size. On each side and for each possible signed boundary implication $U\to V$, use one independent raw pair $u,v$ and keep $\neg U\lor u$, $\neg v\lor V$. Even parity projects to $U\to V$, since $u=v$. At odd parity choose $u=1,v=0$. Use mate-to-literal implications for units and two conflicting units for the empty relation. Guarding by $\neg a_0$ gives legal retained width-three clauses via the shared compiler. The two sides share only the boundary blocks, each of which uses just its first bit. A central boundary bag and one leaf bag per switch with its endpoints give a decomposition. Fix the boundary parities. Varying the side weights to pin their independent phase choices gives the hard matrix. The statement concerns linear summaries with a fixed bilinear join. A single unweighted aggregate may admit other methods. [Connection-matrix methods in Bodlaender, Cygan, Kratsch and Nederlof](https://arxiv.org/abs/1211.1505)

## Conditional time lower bounds

Under ETH, $2^{o(t)}L^{O(1)}$ time for decision is impossible even on legal width-six preparations with a full old image. Start from sparse 3-SAT by sparsification. Split the occurrences of each variable into copies tied by a directed cycle of implications. Add a second copy with no original occurrence when needed. Each copy occurs with both signs and at most three times in total. The size remains linear. The Segment Cover reduction of Alipour and Parsa uses one pair per opposite-sign occurrence edge and a constant number of pairs per clause, so it is now linear. For a clause with $j$ literals, use $j$ slots and one choice pair for each adjacent pair of slots. These choices can cover all except any chosen slot and always leave some slot uncovered. This is the clause property their reduction uses. The construction in [FullOldImage.md](FullOldImage.md) then uses linearly many active data blocks and has polynomial explicit size. One bag containing those blocks, with singleton bags for unused blocks, has width $O(n)$ for the original sparse $n$-variable formula. [Alipour and Parsa](https://arxiv.org/abs/1805.07724) · [Impagliazzo, Paturi and Zane](https://doi.org/10.1006/jcss.2001.1774)

The counting lower bound reduces connected spanning edge subsets to one paired-XOR image count. Let $H=(V,E)$ be connected with root $s$, $n=|V|$ and $m=|E|$. Use one primary raw pair per vertex with first bit $x_v$ and an unused partner. Pin $x_s=1$. For each edge $uv$, introduce a fresh pair $(a_e,b_e)$ and the four implications $a_e\le x_u,x_v\le b_e$. At even parity this requires $x_u=x_v$. At odd parity $(a_e,b_e)=(0,1)$ extends every endpoint assignment. For each vertex add $q=m+1$ independent further pairs $(a,b)$, each with $a=1$ and $b\to\neg x_v$. An even parity pins $x_v=0$ and an odd parity leaves it free.

For the edge set $F\subseteq E$ specified by the even edge switches, let $C_s(F)$ be the root component in $(V,F)$. Each raw lift is constant on the components and is one on $C_s(F)$. Pin switches on $C_s(F)$ must be odd. All other pin parities are independent, since making the other components zero satisfies them. With $B=2^{m+1}$, the paired-XOR image count divided by the independent primary factor $2^n$ is

$$
 S(H)=\sum_{F\subseteq E} B^{n-|C_s(F)|}.
$$

The constant digit in base $B$ is the number of connected spanning edge subsets, which is at most $2^m<B$. The formula has $O(nm+n+m)$ raw pairs. A decomposition of $H$ extends by a bag of size three per edge switch and a size-two bag per pin. A cut ordering of width $c$ supplies a path decomposition of width at most $c$ by retaining the next vertex and every earlier vertex with a neighbor at or beyond it. For each switch repeat its assigned path bag with all existing vertices retained and add the switch to that copy. This keeps width $O(c+1)$ even for a supplied path decomposition.

Guard every raw clause and place the pairs at distinct exterior sources of an explicit two-bit pyramid. The width-six guarded compiler with at most two payload literals prepares the configuration without $A$. The old image is full. Nothing is lost at $p_a=1$, and at $p_a=0$ the survivors are the paired-XOR image with unused pyramid bits free. Subtract the number of losses from $2^{N-1}$ on an $N$-block pyramid and divide by the known factors for unused and primary parities. These operations return $S(H)$ from one unweighted count. The interaction graph parameter excludes the common guard and has the same width bound after adding isolated blocks. [Guarded compiler](ParityProjectionCompiler.md)

Connected spanning edge subsets on connected $H$ are counted by $T(H;1,2)$. Theorem 1.1 of Mannens and Nederlof excludes time $2^{o(c\log c)}|H|^{O(1)}$ under ETH for this evaluation with a supplied cut ordering. Disconnected inputs reduce to the product over their connected components, using the inherited orderings. This gives the stated lower bound. [Mannens and Nederlof](https://doi.org/10.4230/LIPIcs.ESA.2023.82)

The lower bound also holds when the interaction graph has maximum degree three and each data raw bit occurs in at most five retained clauses. Repeat bags of the supplied path decomposition until each bag processes at most one raw clause. In each block's contiguous interval of bags use one distinct pair copy per bag and equate both raw coordinates on consecutive copies. Every model extends uniquely to the copies, and the paired-XOR image preserves its size by repeating original parity coordinates. A copy has at most two copy-neighbors and one formula-clause neighbor. Each coordinate occurs in at most two clauses per copy-link and once in the original clause. Transition bags containing the copies from two adjacent bags verify their equalities and keep the width at most twice the former bag size minus one. Guard and compile as above.

An independent reduction from Directed Feedback Arc Set extracts compatible permutations of separator variables from a signed coefficient. It uses one unweighted query after encoding the coefficients as digits. [Alternative lower-bound proof](ParityLossCountingLowerBound.md)

## Lean verification

[ParityLossPaths.lean](ParityLossPaths.lean) checks the path-balance certificate, optional implication and zero-pin switches, and the condition and count for pin parities on a root component. [ParityPairWeight.lean](ParityPairWeight.lean) checks the equality switch and the parity multiplicities for the independent copies in the alternative reduction. [SignedShuffles.lean](SignedShuffles.lean) checks the signed introduction and join identities, the recursive rank-level sum, and the subset sum that isolates the permutation rows. The complete algorithms, conditional reductions and rank factorizations are proved in the text.
