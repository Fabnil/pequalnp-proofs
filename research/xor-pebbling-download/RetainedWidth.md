# Retained width and the cost of updating a parity image

Let $G$ be a finite acyclic directed graph with at most two parents per vertex, a unique sink, and a source $a$ reaching the sink. Each vertex $v$ has raw bits $v_0,v_1$. Expand the pebbling contradiction after substituting $v=v_0\oplus v_1$. Let $A=a_0\lor a_1$ be one of its expanded source clauses at $a$. A configuration $C$ contains the retained clauses of an ordinary resolution and erasure history that has not loaded $A$. Write $\operatorname{Ext}_C(p)$ for the existence of a raw satisfying assignment of parity $p$. Retained width is the maximum clause width in $C$ before the download.

At retained width three each point query reduces to at most two 2-SAT instances. Deciding whether **any** parity is lost is nevertheless $\mathsf{NP}$-complete at that width. Both lower bounds hold on pyramids with width-six preparations. Deletion is NP-complete even with a full old image and a fixed first-bit selector before the download. The point upper bound permits arbitrary preparation width. [Full-old-image theorem](FullOldImage.md)

| Retained width | One parity query | Is any parity lost? | Number of lost parities |
| --- | --- | --- | --- |
| At most two | Logspace via at most three product boxes | Logspace | Polynomial time |
| At most three | $\mathsf{NL}$-complete | $\mathsf{NP}$-complete | $\#\mathsf P$-complete |
| At most four | $\mathsf{NP}$-complete | $\Sigma_2^{\mathsf P}$-complete | |

Counting hardness is under polynomial-time metric reductions. The algorithms take the graph, clauses, and any requested parity explicitly under the reachability promise. They need no preparation history. The lower bounds produce promised configurations. At width four the guarded compiler gives the point lower bound and its quantifier construction gives the deletion lower bound even with a full old image. The width-four deletion algorithm guesses $p$ and a compatible old lift, and asks an NP oracle whether $p$ has a new lift. [Guarded compiler](ParityProjectionCompiler.md) · [Quantifier construction](DerivedPyramid.md)

## A model subcube decreases the width

Set $q_v=0$ when $v$ is reachable from $a$, including $a$ itself, and $q_v=1$ otherwise. At the sink $q=0$. Every other source has $q=1$. If an internal vertex has $q=0$, one parent has $q=0$, so every original pebbling implication holds. Fix $a_0=a_1=0$ and choose all other first coordinates independently. Set each second coordinate to its first coordinate XOR $q_v$. These assignments satisfy the expanded formula with $A$ removed, including the remaining source clause $\neg a_0\lor\neg a_1$ at $a$. Soundness gives the same product subcube of models for $C$.

For a query $p$, write $z_v=v_0$ and substitute $v_1=z_v\oplus p_v$. On the reference subcube $p=q,z_a=0$, a retained clause must contain a literal at $a$ fixed true or two raw literals on one block that become opposite signs. In the absence of both, choose each unfixed $z_v$ to falsify the common sign of its literals and thereby falsify the clause. One can check this certificate by scanning each clause against a supplied $q$.

At the query $p$, fix $z_a=b$. A reference literal at $a$ is now true or is removed. A reference complementary pair on one block either stays complementary, making the clause true, or becomes equal and contracts to one literal. Every surviving clause strictly decreases in width. Rephasing, substitution, tautology deletion and contraction preserve truth on the chosen phase. The download admits only $b=1$ when $p_a=0$ and both phases when $p_a=1$. An empty normalized clause makes its phase infeasible. The old image allows both phases at every $p$. The normalization algorithm does not need the reference word.

At width three normalization uses logspace. A 2-CNF with no empty clause is unsatisfiable exactly when its implication graph has a literal mutually reachable with its negation. Closure under complement gives the $\mathsf{NL}$ upper bound. Fixing any list of raw bits just adds unary constraints, allowing recovery of a lift in polynomial time by successive feasibility tests. [Implication graph test](https://mathweb.ucsd.edu/~sbuss/CourseWeb/Math268_2007WS/2SAT.pdf) · [Logspace complement closure](https://people.cs.umass.edu/~immerman/pub/space.pdf)

For $\mathsf{NL}$-hardness take a directed graph with terminals $s,t$. Form the Horn 2-CNF with units $U_s,\neg U_t$ and one implication $U_i\to U_j$ per edge. It is satisfiable exactly when $t$ is unreachable from $s$. Guard every clause by $\gamma=\neg a_0$, using the compiler with at most two payload literals and no input anchors, and query the all-zero parity vector. The guard allows all old parities. The new axiom forces $a_0=1$ on this query and leaves the Horn 2-CNF. The explicit pyramid and configuration can be written in logspace. Guarded 3-CNF gives the analogous $\mathsf{NP}$-hardness at width four.

## Width two gives product boxes

Fix the raw control pair $(a_0,a_1)$. A width-two clause with a reference literal at $a$ restricts at most one other block. A width-two clause with a reference complementary pair is contained in a single block. The other first-bit choices are independent, so the allowed parity words form a product box, possibly empty. Before the download there are four boxes and after it there are three. Scanning the explicit clauses tests both first-bit values for each parity at each block. The union of the surviving boxes gives a DNF with at most three conjunctions.

Only the $00$-box can contribute lost parities. They have $p_a=0$ and survive exactly in the $11$-box. For nonempty $00$-box, inclusion in the $11$-box reduces to checking containment of corresponding factors, in logspace. Subtract the intersection size from the $00$-box size to count lost parities. Inclusion-exclusion gives the cardinalities of both images in polynomial time. At any fixed parity, the raw lift count in each phase is zero or a power of two.

## Width-three deletion recognizes choices from conflicting groups

Take $R$ candidates partitioned into $m$ groups and an undirected conflict graph on the candidates. A feasible choice is a conflict-free set meeting every group. There is a width-three configuration with one exterior block $i=(u_i,v_i)$ per candidate. Call $i$ active when $p_i=0$. For $p_a=0$, a parity is lost exactly when its set of active candidates is a feasible choice. All other parity coordinates are irrelevant.

Put $Q_i^+=u_i\lor v_i$ and $Q_i^-=\neg u_i\lor\neg v_i$. Orient each conflict from its later candidate $i$ to its earlier candidate $j$. For each sign $\sigma\in\{+,-\}$ retain both $Q_i^\sigma\lor u_j$ and $Q_i^\sigma\lor\neg v_j$. When $i$ is odd both signs of $Q_i^\sigma$ are true. When $i$ is even, one sign is false, so the clauses force $(u_j,v_j)=(1,0)$. Therefore old feasibility requires a conflict-free active set. Conversely, assign $10$ to every inactive block and choose either even orientation at every active block. This satisfies the conflict clauses and leaves all active orientations free.

Take $m+1$ first-bit variables $s_0,\ldots,s_m$ at exterior data blocks. Retain $\gamma\lor s_0$ and $\gamma\lor\neg s_m$. For each candidate $i$ in group $k$, indexed from 1, retain

$$
 \gamma\lor\neg s_{k-1}\lor u_i,\qquad
 \gamma\lor\neg v_i\lor s_k .
$$

Before the download choose $a_0=0$. After it, at $p_a=0$, the guard is false and an active candidate in group $k$ implies $s_{k-1}\to s_k$. If each group is hit, these implications contradict the two units. If a group $k$ is missed, choose $s_j=1$ for $j<k$, $s_j=0$ otherwise, the even orientation $u_i=v_i=s_{l-1}$ for an active candidate in group $l$, and $10$ for inactive candidates. This is a new lift whenever the active set is conflict-free. At $p_a=1$, the axiom is already true for every raw lift. These arguments cover empty groups and the case $m=0$.

Place candidates at $(i,R+2-i)$ for $i=0,\ldots,R-1$, with rows counted from the bottom. Each earlier candidate reaches each later one, with an exterior left step at each row. At every earlier vertex derive the ordinary exterior parity premises and transport the required signs $u_j,\neg v_j$ to the later endpoints. This gives the unguarded conflict clauses. An internal exterior origin supplies both ordinary parity premises, so the first step can retain its signed literal by resolving on the other raw coordinate. Place $s_j$ at the bottom in column $R+3+j$, and take height $H=R+m+5$. All origins have row plus column at most $H-2$, and reach both exterior endpoints at row $H-2$. The guarded units and implications use the sink compiler with at most two payload literals. Track the diagonal and the two endpoint paths for each signed literal, layer by layer. This uses $O(H^2+|C|)$ steps and $|C|+O(H)$ live clauses. The preparation has width at most six and omits $A$.

## Exact loss counts

Given a 3-CNF $F$, make a group with one candidate per value of each variable. Make a group per clause with one candidate per ordered literal. Put conflicts between all pairs within each group. A clause candidate at position $j$ also conflicts with any variable choice making its own literal false or some earlier literal true. A conflict-free set meeting all groups selects one value per variable and exactly the first satisfied literal in each clause. Projection to variable choices is a bijection with the satisfying assignments of $F$. This includes unused variables, repeated literals and empty clauses.

Each such set fixes the parities of the $R$ candidates and of $a$. The other $N-1-R$ parity bits are free. Consequently,

$$
|\operatorname{Ext}(C)\setminus\operatorname{Ext}(C\cup\{A\})|
   = 2^{N-1-R}\ \#\operatorname{SAT}(F).
$$

This proves NP-hardness of deletion and $\#\mathsf P$-hardness of the exact loss count. The membership proofs guess a parity and test both images deterministically via the point algorithm. Preservation is coNP-complete at width three. This conflict construction can have a nonfull old image.

## Fullness of either image at width three

Fullness of the old or the new image, with no promise of old fullness, is coNP-complete at width three. The point algorithm gives membership. The following hardness construction always has equal old and new images.

Given a 3-CNF, make one switch $(u_i,v_i)$ per literal occurrence. Build two directed graphs with independent stage variables. The first graph concatenates a gadget per formula variable. In each gadget there are two paths, one per truth value. The path for a value passes through the switches for the occurrences it falsifies. Each switch edge in this graph is enabled at $p_i=0$, via $s\to u_i,\ v_i\to t$ for an edge from $s$ to $t$. An empty occurrence path gives an ordinary implication edge. The second graph concatenates a gadget per clause with one parallel edge per literal occurrence. Its switch edge is enabled at $p_i=1$, via $s\to v_i,\ \neg u_i\to t$. In each graph impose first stage true and last stage false. These constraints are feasible precisely if its enabled graph has no path between the two stages. Inactive switches can be set to $10$ in the first graph or $11$ in the second. At an enabled switch choose the intermediate orientation using the tail stage's truth value.

Guard the first graph's edges by $\neg a_0$, its endpoint units by $\neg a_0\lor a_1$, the second graph's edges by $\neg a_1$, and its units by $\neg a_1\lor a_0$. The raw phase $10$ tests the first graph and $01$ tests the second. At $00$ all clauses are true. At $11$ only the edge constraints apply. Set all first-graph stages true, all second-graph stages false and each $u_i=1$. Thus every parity with $p_a=0$ extends before and after the download. For $p_a=1$ a hole occurs exactly when both enabled graphs have a path. A first-graph path selects a truth assignment and requires each occurrence falsified by it to be even. A second-graph path chooses an odd occurrence in each clause. Joint paths give a satisfying assignment, and every satisfying assignment gives joint paths by making its true occurrences odd.

Use exterior sources for stage bits and occurrences, and the single-literal guard compiler for the edge clauses. Swapping the raw coordinates of $a$ supplies guard $\neg a_1$. To derive a mixed-guard unit with guard $\Gamma$, start at the first boundary child with the internal axioms whose negative parent pair at $a$ is exactly $\Gamma$. Cancel the exterior parent to get the two signed parity premises carrying $\Gamma$. Later on the boundary, strip the exterior parent before resolving against the guarded parent. The width drops to four and the guarded partner resolution raises it to at most five. At the sink eliminate both head bits, then strip the exterior parent with the unit's raw payload literal, and finally strip the boundary parent with the mixed guard. This gives $\Gamma\lor\ell$ by width-six preparation without $A$. The retained width is at most three.

The two hardness constructions above allow general old images or preexisting holes. For the full-old-image promise use the separate [interval-pair reduction](FullOldImage.md).

## Fixed-configuration reachability

Fix $m$ input vertices and terminals $s,t$. Place first-bit variables $U_i$ at $m$ exterior sources and put each edge switch $z_{ij}$ at an exterior descendant of every such source. Interpret $p_{z_{ij}}=0$ as a present edge. Retain guarded units for $U_s,\neg U_t$, and the two width-three clauses $\gamma\lor\neg U_i\lor z_{ij,0}$ and $(\neg z_{ij,0}\lor\neg z_{ij,1})\lor U_j$ for each potential edge. Use the sink compiler for the first family and exterior signed transport for the second. Explicitly, with $M=m^2$, use source columns $M+2,\ldots,M+m+1$, switch columns $2,\ldots,M+1$ at row $M+m+2$ and height $2M+2m+5$. The left-or-stay paths stay exterior both between these rows and onward to the two final exterior endpoints.

Before the download choose $a_0=0$ and all switch first bits zero, so all parities extend. After the download this choice works on $p_a=1$. For $p_a=0$, the two clauses force $U_i\to U_j$ on present edges, and every labeling satisfying the edge implications lifts by choosing $z_{ij,0}=U_i$. The updated predicate is $p_a\lor[t\text{ is unreachable from }s]$. It is monotone in its parity inputs. Set $p_a=0$, identify the two switch coordinates for each unordered pair and dualize to obtain undirected connectivity. For these configurations with $N=\Theta(m^4)$ vertices, exact fan-in-two monotone circuits have depth $\Omega(\log^2 N)$ and exact monotone formulas have size $N^{\Omega(\log N)}$. [Karchmer and Wigderson](https://doi.org/10.1137/0403021)

## Raw and projected counts

For a 2-CNF $F$ on $k$ first-bit data variables, retain its clauses guarded by $\gamma$. At all-zero parity the new raw lift count is $2^{N-1-k}\#F$, and the old count adds $2^{N-1}$ lifts from $a_0=0$. For projected counts also retain the anchors $\gamma\lor\neg x_1$ at the data blocks. Their first bits equal their parity bits on the active half, and the new image has size $2^{N-1}+2^{N-1-k}\#F$. Both constructions have a full old image. In the anchored construction the number of lost parities is $2^{N-1-k}(2^k-\#F)$. Thus counting losses is also \#P-complete under the promise of a full old image, under metric reductions. [Valiant on counting monotone 2-CNF models](https://doi.org/10.1137/0208032)

For a scaling reduction with full old and new images, duplicate each variable of a monotone 2-CNF into first-bit variables $X_i,Y_i$. Cross clauses express each original clause with one $X$ and one $Y$ literal and enforce $X_i=Y_i$. Put $Y_i$ at exterior sources $(0,k+i)$ and $X_i$ at exterior descendants $(2k,i)$, for $1\le i\le k$. A height of $3k+1$ suffices. Transport each signed $Y$ literal to its $X$ head and keep the corresponding sign of $Q_X$ with that $Y$ literal. At all-zero parity the clauses enforce the original formula and equalities. At other parities a clause becomes true or keeps the same first-bit requirement. All-one data first bits witness both full images. The old and new all-zero fiber counts are $2^{N-2k}\#F$ and $2^{N-2k-1}\#F$, respectively. Scaling preserves relative approximation.

For completeness, metric hardness for the monotone 2-CNF count follows from the same conflict graph used for 3-CNF loss. With $R$ candidate vertices and $m$ groups, independent sets of size $m$ are in bijection with satisfying assignments. Replace each vertex by $R+2$ independent copies, making each original edge complete bipartite across its copies. If $c_j$ is the original number of independent sets of size $j$, the new count is $\sum_{j=0}^m c_j B^j$ with $B=2^{R+2}-1>c_j$. Integer division by $B^m$ extracts $c_m$. Independent sets are models of a monotone positive 2-CNF by taking a variable to be false exactly at a selected vertex.

## Lean scope

Lean checks the clause certificate, exact normalization, strict width decrease and the permitted control phases. It verifies the reference subcube directly for the expanded pyramid axioms, and the loss characterization for arbitrary directed conflicts and a finite index of groups using raw switch clauses and endpoint units. Geometric preparations, complexity reductions, counting applications and monotone bounds are proved in the text. [Normalization](PhaseNormalization.lean) · [Pyramid specialization](PyramidReferencePhase.lean) · [Deletion equivalence](RetainedWidthDeletion.lean)

The predicate examined here is the exact image after one step. The pebbling literature uses semantic projection to transfer space lower bounds. [Nordström's survey](https://lmcs.episciences.org/1111/pdf#page=47)
