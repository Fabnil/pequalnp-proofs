# Idle valuations for two mutually exclusive implication gates

Consider a raw 2-CNF gadget on two pairs of Boolean terminals $(s,t)$ and $(u,v)$ and auxiliary raw variables. A phase chooses the XOR of each of a collection of disjoint auxiliary pairs. Let $G_p$ denote the gadget at phase $p$. Fix an idle terminal assignment $A_0$ on $(s,t)$ and $B_0$ on $(u,v)$, independent of the phase.

Suppose that at every phase the projection of $G_p$ with $B_0$ pinned onto $(s,t)$ is exactly either the implication $s\to t$ or the full square. Likewise, with $A_0$ pinned its projection onto $(u,v)$ is exactly either $u\to v$ or the full square. Call an implication enabled when its cofactor has the implication relation. If each implication is enabled at some phase and no phase enables both, then

$$
A_0=B_0=(0,1).
$$

In particular, each marked gate must go from a false terminal to a true terminal in the idle assignment. A rail cannot have two such occurrences joined in series by permanent implication wiring if it must admit one idle assignment satisfying that wiring. More generally, such an idle assignment already fails for any permanent implication path from the target of a marked gate to the source of a marked gate. This includes a cyclic completion by a permanent path back to the same source. The conclusion concerns the specified cofactor interface and fixed idle assignments.

## Proof

Neither idle assignment can be $(1,0)$. At a phase enabling that rail, the other rail has a full square in its cofactor, so the common idle assignment is feasible there. The enabled cofactor excludes the common idle assignment if the enabled rail is idle at $(1,0)$.

Write $E$ for the unpinned raw implication graph. For each queried pair its phase adds one of the two matchings on its four signed ports, with implications in both directions. Reversing and complementing a path preserves all switch requirements. A path is compatible if all used matching edges occur in one phase.

An enabled implication has a compatible path in $E$ with the enabled switches and **no** idle-pin edges. For the first implication, $s=1$ and $t=0$ are individually feasible under the pins but jointly infeasible. The implication graph of the pinned cofactor contains $s\leadsto t$. If a pin edge $\bar c\to c$ were used, the prefix to $\bar c$ before the first such edge would contradict feasibility of $s=1$ under those pins. The same argument applies to the second implication. The ordinary 2-CNF path criterion used here follows from forward closure of the individually feasible units $s,\bar t$ and reversal with complementation of one of two paths meeting at opposite literals.

Choose these paths $P:s\leadsto t$ and $Q:u\leadsto v$ from phases enabling their respective implications. If their switch requirements agree, a common phase contains both paths and enables both implications. Thus some switch used by $Q$ has a mode opposite to a switch used by $P$ in the same pair.

If $B_0=(1,1)$, let $w$ be the tail of the first such switch on $Q$. The old path $P$ visits $w$ or $\bar w$, because its opposite matching uses one literal on each coordinate of that pair. The prefix of $Q$ ending at $w$ agrees with all of $P$. In the first case append the suffix of $P$ to obtain a compatible path $u\leadsto t$. In the second append the reversed and complemented prefix of $P$ to obtain $u\leadsto\bar s$. The former contradicts the feasibility of $(s,t)=(0,0)$ under $B_0$ at every phase. The latter contradicts the feasibility of $(s,t)=(1,1)$ there.

If $B_0=(0,0)$, let $w$ be the head of the last conflicting switch on $Q$. Its suffix from $w$ agrees with all of $P$. If $P$ visits $w$, prepend its prefix to get a compatible path $s\leadsto v$. If $P$ visits $\bar w$, append its suffix after the reversed and complemented suffix of $Q$ to get $\bar v\leadsto t$. These contradict the feasibility under $B_0$ of $(s,t)=(1,1)$ and $(s,t)=(0,0)$, respectively, at every phase.

This leaves $B_0=(0,1)$. Exchanging the two rails gives the same conclusion for $A_0$.

The forced idle assignment can occur. For one auxiliary pair $(a,b)$ take $s\to a$, $b\to t$, $u\to a$, and $\neg b\to v$. Pinning $(u,v)=(0,1)$ makes the last two implications automatic and leaves $s\to t$ active at even parity. Pinning $(s,t)=(0,1)$ leaves $u\to v$ active at odd parity. Both cofactors are full in their inactive mode. The obstruction is to composing this fixed idle interface along a serial rail.
