# Signed clock comparisons with tree-decomposed interactions

The [row coding bound](row-coding.md) applies to signed scores when they have a suitable tree of raw-bit bags. Let \(Q\) be a real score written as a sum of bag functions \(g_t\) on a finite rooted tree. Each bag is a subset of the raw Boolean cells. Require the running-intersection property: bags containing any particular cell form a connected subtree. Let \(a\) bound the number of distinct rows per bag. Assume \(Q\ge0\) on all tables, \(Q>0\) when any row is empty, and that each bag function has row degree at most \(d=B-c\). On every edge, the intersection of its two bags contains at most \(d\) cells of each row separately. The size of an entire intersection can exceed \(d\).

Under these hypotheses the density of \(Q=0\) under the product row law \(\rho\) satisfies
\[
 \rho^{\otimes m}(Q=0)\le (1-\eta(B,c))^{m/a},
\]
with \(\eta(B,c)\) as in the coding bound. No sign condition on the individual bag functions is needed.

## Eliminating signs while preserving row degree

For node \(t\) with parent \(p\), let \(S_t\) be their intersection; at the root let \(S_t\) be empty. Given an assignment on \(S_t\), define
\[
 M_t(x_{S_t})=\min_{x_{B_t\setminus S_t}}
       \left(g_t(x_{B_t})+\sum_{u\text{ child of }t}M_u(x_{S_u})\right).
\]
Here \(B_t\) denotes the bag at \(t\). The running-intersection property makes the descendant interiors independent once the parent bag is fixed. Thus each message is the conditional minimum of the subtree score, and the root message is \(\min Q\). The residual
\[
 R_t(x_{B_t})=g_t(x_{B_t})+\sum_{u\text{ child of }t}M_u(x_{S_u})-M_t(x_{S_t})
\]
is nonnegative by the defining minimum. Summing residuals cancels all nonroot messages. If \(\min Q>0\) the accepting set is empty. Otherwise \(Q=\sum_t R_t\). Each message uses only its separator cells, so fixing other rows leaves a function of at most \(d\) bits of the selected row. This preserves row degree at most \(d\) when forming \(R_t\). The coding bound now applies. The minimum recursion is the usual exact tree min-sum computation. The additional restriction here is on how many cells of a single row each separator reads, which keeps the required polynomial degree. [Tree min-sum and reparameterization](https://doi.org/10.1023/b%3Astco.0000021412.33763.d5)

Even a dense row interaction graph can come from such a tree. Divide the rows into groups of \(B\) and assign \(B-1\) bits of each row to its neighbors in the group, one bit per neighbor. Place a pair cost on the corresponding two bits. For example, charge their squared difference and also charge \(1-x\) on the remaining private bit of each row. This is a sound zero certificate. The raw pair bags and private-bit bags are disjoint, so they can be joined by empty separators. At the row level the interactions form disjoint \(B\)-cliques. A bound using a common independent set of rows loses a factor of \(B\) on this graph, while the tree argument loses at most a factor of two.

## Strict thresholds with an integer maximum

Suppose the score \(p\) is integer-valued, sound as a strict threshold \(p>0\), and has positive maximum \(C\). Apply the minimum recursion to \(Q=C-p\) over a tree with \(s\) integer-valued bag functions. Assume each bag contains at most \(d\) cells of each row. This additional bag bound ensures that even an arbitrary threshold test of a residual has row degree at most \(d\). Every accepted table has nonnegative integer residuals with sum at most \(C-1\). Choose a budget vector \(b_t\ge0\) of integers with \(\sum_t b_t\le C-1\). The condition \(R_t\le b_t\) for all \(t\) is a sound zero certificate, using nonnegative penalties \([R_t>b_t]\). Every accepted table belongs to one of these certificates by taking its actual residuals as the budgets. This gives
\[
 \rho^{\otimes m}(p>0)\le
   \binom{s+C-1}{C-1}\,(1-\eta(B,c))^{m/a} .
\]
At \(C=1\) the residual budget overhead disappears, and the weaker separator condition of the zero-case theorem suffices.

For a direct clock application, consider the safe two-shift model with full rank at least two, singleton start and probe state both \(2\), a fixed probe layer \(t\), signed height \(P_t=0\) there and terminal signed height \(P_T=N-2\) on every input. The full signed span is at most \(N-1\), so each signed height is at most \(N-1\) since \(P_0=0\). In the prefix polarity the [clock cover](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds) has no residual intersection, since its residual strict comparison \(2-P_t-2>0\) is false. Each remaining comparison has form \(2+P_i-N>0\) and maximum at most one. In the suffix polarity the possible public offset comparison is false, since \(N-2-(P_T-P_t)=0\), and the tests \(P_j-P_T>0\) again have maximum at most one. If each comparison admits the above tree of signed factors with row degree at most \(B-c\), separators of at most \(B-c\) cells per row and at most \(a\) rows per bag, the respective prefix or suffix must contain at least \((1-\eta(B,c))^{-m/a}\) tests. The state width, coefficient magnitudes and density of the row interaction graph are unrestricted in this conclusion. The factor structure is a hypothesis on the comparison scores.

## A limitation of scope conditions on monomials

A nonnegative sound zero certificate with two-row monomials can require a much larger scope in any nonnegative decomposition. Take \(B\ge4\), \(1\le h<m\), and
\[
 Q(X)=\sum_i(1-X_{i,B})+\left(\sum_i X_{i,1}-h\right)^2 .
\]
It is nonnegative, has degree at most two, and is positive when any row is empty. Each of its monomials uses at most two rows. On the face with every last bit one, its zero set consists of all configurations with exactly \(h\) first bits one, with the remaining bits free. Every partial assignment of that face on at most \(a\le\min(h,m-h)\) rows extends to the zero set. Thus any nonnegative penalty of scope at most \(a\) that vanishes on the zero set also vanishes on the entire face. A sum of such penalties cannot represent \(Q\) even just at the level of its zero set. The example isolates the hypothesis used by the coding and tree arguments. The min-sum reduction, the budget cover and the clock transfer are written proofs.
