# Losing a parity with a full initial image

**Theorem.** In a two-bit XOR pyramid let $A=a_0\lor a_1$ be the positive expansion at the leftmost source. With retained width at most three, deciding whether the first download of $A$ removes any parity is NP-complete even when the old image is the whole cube. The lower bound uses ordinary width-six resolution and erasure, with $A$ absent from the preparation. On the hard instances a fixed word for the first raw bits gives an old lift at every parity. Both old and new raw lift counts at any specified parity are polynomial-time computable on these instances.

The point algorithm in [RetainedWidth.md](RetainedWidth.md) gives membership. The reduction uses the Segment Cover problem of Alipour and Parsa. Given pairs of closed rational intervals in $[0,1]$, choose one interval from each pair so that their union covers $[0,1]$. The problem remains NP-complete when all the intervals have equal length. [Alipour and Parsa, Theorems 1 and 2](https://arxiv.org/pdf/1805.07724#page=9)

Sort the endpoints together with 0 and 1 and index the gaps by $0,\ldots,M-1$. Every interval with endpoint ranks $l,r$ is represented by the integer range $[l,r)$ of gaps. Covering all gaps is equivalent to covering $[0,1]$, because the intervals are closed. In a pair with a contained interval always choose the larger interval. The other pairs can be written as $([l,r),[s,t))$ with $l\le s$ and $r\le t$. Thus an overlapping pair with incomparable intervals and a disjoint pair obey the same two inequalities.

## A two-switch relation

Let $L,R,U,V$ be four first-bit stage values satisfying $U\to L$ and $V\to R$. Let $(x_0,x_1)$, $(y_0,y_1)$ be two data blocks. Put $\gamma=\neg a_0$ and guard the five binary clauses below by $\gamma$:

$$
R\lor x_1,\qquad \neg U\lor y_1,\qquad
\neg x_0\lor y_0,\qquad x_0\lor\neg y_0,\qquad x_1\lor y_1.
$$

Retain two further clauses without a guard:

$$
(x_0\lor x_1)\lor V,\qquad (y_0\lor y_1)\lor\neg L.
$$

When $\gamma$ is true, $x_0=y_0=1$ satisfies both unguarded clauses for any pair of prescribed parities. When $\gamma$ is false, put $z=x_0=y_0$ and write $p_x=x_0\oplus x_1$, $p_y=y_0\oplus y_1$. The existence of the two orientations is exactly the following relation.

| $(p_x,p_y)$ | Feasible stage values |
| --- | --- |
| $(0,0)$ or $(1,1)$ | All, with $x_1=y_1=1$ |
| $(1,0)$ | $\neg L\lor R$ |
| $(0,1)$ | $\neg U\lor V$ |

At $(1,0)$, the first unguarded clause is true and the second is $z\lor\neg L$. Gauge $z=0$ requires $\neg L$ and $\neg U$, equivalent to $\neg L$ by the order. Gauge $z=1$ requires $R$. At $(0,1)$, the second unguarded clause is true and the first is $z\lor V$. Gauge $z=0$ requires $V$ and $R$, equivalent to $V$ by the order. Gauge $z=1$ requires $\neg U$. Equal parities force $x_1=y_1=1$ by the last guarded clause and then satisfy every clause.

## From the switches to a cover

Take stage first bits $S_0,\ldots,S_M$ as data variables. Guard each of $S_0,\neg S_M,S_{j+1}\to S_j$ by $\gamma$. When $\gamma$ is false, the possible stage assignments are precisely $S_j=1$ for $j\le k$ and $S_j=0$ for $j>k$, for a unique $0\le k<M$. For each mandatory range $[l,r)$ add the guarded implication $S_l\to S_r$, which excludes the corresponding gaps. For each remaining pair create a two-switch relation at $L=S_l,R=S_r,U=S_s,V=S_t$. The parities of its two switches select the first interval, select the second, or exclude neither. The required implications $U\to L,V\to R$ hold on every stage assignment.

All clauses are satisfiable before the download by setting $a_0=0$, every switch first bit to 1 and every other first bit to 0. Each second bit is obtained by XOR with its specified parity. The same lift satisfies $A$ at $p_a=1$. At $p_a=0$ after the download the control is $11$, so the stage assignment must choose a gap omitted by the mandatory and selected intervals. For any such gap, the local relation independently supplies raw lifts of all switch blocks. The remaining raw partner bits are fixed by the prescribed parities, and unused blocks are free. A parity is therefore lost exactly when $p_a=0$ and the selected intervals together with the mandatory ones cover all gaps.

If a pair selects neither interval, it may be replaced by an arbitrary choice from that pair without losing any covered gap. Conversely every cover supplies a losing parity by choosing a suitable unequal parity pair at each switch. This proves both directions of the reduction with an initially full cube.

## Width, size, and raw counts

Let $K$ be the number of pairs represented by switches and $Q=2K$. Place the $M+1$ stage blocks at bottom columns $Q+3,\ldots,Q+M+3$. Place switch $j$, for $0\le j<Q$, at $(M+2+j,Q+1-j)$. Take height $H=M+Q+7$. All origins lie outside the left boundary and have row plus column at most $H-2$. Each stage source reaches the first switch by an exterior left-or-stay path. From there the switch positions form a single decreasing-column path. The exterior signed transport derives each unguarded clause by carrying its stage literal along these paths to the relevant switch. If $Q=0$, no switch paths are needed. Transport from each stage or switch to the two exterior endpoints in row $H-2$ supplies the payload bank for the shared sink compiler. Every guarded clause carries at most two raw payload literals. The local inferences in [ParityProjectionCompiler.md](ParityProjectionCompiler.md) give width at most six. There are $O(M+K)$ retained clauses. Process the paths layer by layer, with at most one switch-diagonal path and two endpoint paths per required signed literal. The preparation has $O(H^2+|C|)$ steps and $|C|+O(H)$ clause space, omits $A$, and depends only on the cover instance.

For a fixed parity and phase $a_0=0$, only the two unguarded clauses per pair constrain the other blocks. Each switch is adjacent to a single stage literal. Given the corresponding stage first bit, it has two choices if its parity is odd or the stage literal is true, and one otherwise. Sum the product over the two first-bit values of each stage, and multiply the resulting factors over the stages. At phase $a_0=1$, sum over the $M$ possible gaps that avoid mandatory intervals. Given a gap, the product over pairs counts the permitted common values of $z$ by the local truth table. In each phase multiply by two per unused block. Summing the two phases gives the old count. For the new count, include the $a_0=0$ phase exactly when $p_a=1$. All integers have $O(N)$ bits for $N$ pyramid vertices. Thus this lower bound allows a fixed first-bit selector before the update and polynomial-time single-parity counting before and after it.

## Relative approximation of the loss count

There is a scaling reduction from counting independent sets. Given a simple graph, introduce one Boolean variable $Y_{v,e}$ per incidence of a vertex $v$ and an edge $e$. For $e=vw$ use the positive clause $Y_{v,e}\lor Y_{w,e}$. For each vertex link its copies in a directed cycle of clauses $\neg Y_i\lor Y_{i+1}$. When a vertex has only one copy, keep the cycle's tautological clause. An isolated vertex gets its own copy and a private tautological clause.

For each edge put its two incident copies' incoming cycle clauses immediately before and after its positive edge clause, one on either side. These blocks of three exhaust the non-isolated clauses, since each occurrence has one incoming cycle clause. The positive occurrences of a copy are two adjacent points, and its negative occurrence is a singleton. Isolated vertices have both signs at the same singleton. The positive and negative intervals for a copy can always be ordered with nondecreasing left and right endpoints. In particular, a degree-one copy's negative singleton meets one end of its positive interval. Give each copy its own two-switch gadget, retaining both options even for contained or identical intervals.

A lost parity covers every clause point. In the implication cycle, a copy which selects neither sign forces its successor to select true. Iterating then forces the original copy to select true as well. Likewise, any true copy forces all copies on the cycle true. Thus all copies choose a sign and agree at each vertex. The positive edge clauses make the true vertices a vertex cover. Conversely every vertex cover supplies one pattern of all switch parities. With $K$ copies and $N$ pyramid vertices the exact loss count is

$$
 2^{N-1-2K}\,\#\operatorname{IndependentSets}(G).
$$

The power of two accounts for all parity coordinates other than the control and switches. In this counting family every raw bit other than the reused guard occurs in at most six retained clauses. A switch bit occurs at most three times. A stage bit has at most four incident interval endpoints, since each neighboring point is in exactly two literal intervals, and at most two chain or endpoint constraints. This is an approximation-preserving scaling, even with a full old image and polynomial-time raw counts for each queried parity. Counting lost parities is in $\#\mathsf P$ by the deterministic point test. Its relative approximation is equivalent to $\#\mathsf{SAT}$ under approximation-preserving reductions. [Dyer, Goldberg, Greenhill and Jerrum, Theorem 3](https://www.cs.ox.ac.uk/people/leslieann.goldberg/papers/ap.pdf#page=6)

## The role of the unguarded clauses

For the pure single-guard subclass $\gamma\lor D$, with $D$ an arbitrary raw 2-CNF, preservation is equivalent to surjectivity of the paired-XOR image of $D$. In that subclass the old image is also full. The present reduction uses the two unguarded clauses per pair, each valid on the reference model subcube of the pyramid.

There is an obstruction to replacing this particular ordered-cut gadget by raw 2-CNF with additional paired-XOR controls. Prescribe a linearly ordered family of assignments to its stage bits, each bit changing at most once from 0 to 1. Suppose the first and last assignments both admit a lift at every auxiliary parity. If several cut assignments can each be excluded at some auxiliary parity, one auxiliary parity excludes all of them simultaneously.

To prove this, simplify the raw formula at a cut. Clauses involving an auxiliary bit and a stage bit give unit literals on the auxiliaries. Each unit trigger is present throughout a prefix or a suffix of the cut order. A stage-only violation excludes its cut at every parity, so discard those cuts from the list to prove. For any fixed auxiliary parity the base implication graph is satisfiable by the first and last assignments. The two extreme lifts also show that no individually impossible unit and no contradictory pair of units with the same trigger direction can arise. In a satisfiable 2-CNF, any infeasible set of units has a single impossible unit or a pair $a,b$ with a base implication $a\leadsto\neg b$. Indeed, if the forward closure of the units is inconsistent then two of their paths meet complementary literals, and contraposition concatenates the paths. If the closure is consistent, fixing it satisfies all mentions of the fixed variables and leaves a subformula of the satisfiable base formula. Thus every remaining excluded cut is witnessed by a path from a suffix trigger $a$ to the complement of a prefix trigger $b$.

Process the chosen cuts in order, maintaining compatible witness paths for the cuts already handled. If the new path $Q$ conflicts with a previous path's parity choice, take the earliest such previous witness $P$. Follow $P$ up to the tail $u$ of its first conflicting switch arc. The two switch modes are the two perfect matchings between the two signs of the first raw bit and the two signs of the second. An opposite-mode arc shares one endpoint of the conflicting arc. Either $Q$ or its reversed, complemented path therefore visits $u$. Splice the prefix of $P$ into the corresponding suffix. Every used parity choice is consistent, and all witnesses before $P$ remain compatible. The splice starts at the old suffix trigger. Its endpoint is the complement of either the new suffix trigger or the new prefix trigger. The first possibility contradicts feasibility of the last cut at this parity. The second excludes every cut from the first cut covered by $P$ through the new cut, and can replace the witnesses in that range. This proves the claim by induction. In particular, an exact choice between two intervals with different exclusive cuts cannot have a phase for each choice while permitting at most one choice in every phase. The argument applies to this ordered-cut interface.

Simultaneous raw-coordinate swap gives a tractable subclass of the pure problem. If the binary formula is closed under swapping the two coordinates at every block simultaneously, it suffices to check the all-odd phase and every phase with at most two odd blocks. At a given phase, clauses wholly in the odd blocks inherit satisfiability from the all-odd phase, and clauses wholly in the even blocks inherit satisfiability from the all-even phase. A mixed clause and its swapped clause together impose just a unit on the even block. A failure on the even side is witnessed by at most two such units. Keeping just the one or two odd blocks supplying those units leaves a failing phase of weight at most two. The test uses $O(n^2)$ point checks for $n$ blocks.

## Lean verification

[IntervalPairSwitch.lean](IntervalPairSwitch.lean) checks the actual seven clauses, the explicit old lift, the post-download truth table, and the abstract equivalence between eliminating every cut and choosing a cover. [IntervalCoverCounting.lean](IntervalCoverCounting.lean) checks the cyclic propagation of truth labels and the counting bijection. [PairedImplicationPaths.lean](PairedImplicationPaths.lean) checks the path splicing lemma and the small-phase test for swap-symmetric formulas. The physical placement and proof-width bound, the class reduction and the approximation transfer are given in the text.
