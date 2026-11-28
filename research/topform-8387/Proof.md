# Two residual edge bounds for L-meta-8387

Let $U$ be the set of edges outside the stars of a least top-form circuit.
Let $C_0$ be the centreless tops, $J$ the junk ANDs, and $R$ the set
of ORs in $\mathrm{orN}\setminus\mathrm{lam}$. In a bipartite graph
without a 4-cycle, the following cases give
$$
|U|+|M|\le 2|C_0|+|J|+|R|
$$
for every $M\subseteq U$. This is the residual inequality in the
matching reduction of L-meta-8387.
[Desk](https://pequalnp.com/desk/row?gap=L-meta-8387) ·
[Matching reduction](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/R_meta_8387_3.lean)

## No exceptional OR

When $R=\varnothing$, each residual edge is accepted by a centreless
top, and each such top is a conjunction of clauses. A clause consists
of a singleton or a set of neighbours in the graph with $U$ removed.
In particular each clause lies on one side of the bipartition.

If two disjoint residual edges fire the same top, orient them by
colour. Every clause hits their crossed pairs as well, giving a
4-cycle. If two residual edges meet at $p$, some clause misses $p$
because a top rejects the singleton $p$. That clause contains their two
other endpoints. Its centre in the graph with $U$ removed must be $p$
by the no-4-cycle assumption. Both edges would then be old. Hence each
centreless top accepts at most one residual edge and $|U|\le |C_0|$.
[Lean](NoExceptionalOr.lean#L1261)

## One exceptional OR and no centreless top

When $|R|=1$ and $C_0=\varnothing$, all residual edges are accepted by
the same junk AND source. That source admits a conjunction of clauses
of the preceding shape. Each residual edge can be oriented as $(p,b)$
with $p$ adjacent to a common anchor in the graph with $U$ removed.
The source rejects every independent input that contains $p$.

Suppose $(p,b)$ and $(r,d)$ are different residual edges. If $p=r$,
the clause missing the singleton $p$ would contain both $b$ and $d$.
The no-4-cycle argument from the preceding case rules this out. If
$p\ne r$, then $pd$ is a nonedge. Otherwise $p,r$ would share the
anchor and $d$, forcing $d$ to be the anchor and $rd$ to be old. The
source must reject $\{p,d\}$. A clause witnessing rejection contains
both $b$ and $r$ to hit the two residual edges, which puts both
colours in that clause. This is impossible.

Thus $|U|\le 1$. If $U$ is nonempty, the source supplies a junk AND,
and the one exceptional OR supplies the other unit of the budget.
[Lean](OneExceptionalOr.lean#L2934)

The remaining cases include two or more exceptional ORs, or one
exceptional OR together with a centreless top. The files reuse the
verified routing and clause descriptions in L-meta-18392 and add the
residual counts. Both new bounds passed the Lean axiom audit.
[Accepted source](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/Outside/L_meta_18392.lean)
