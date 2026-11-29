The one-gate interval closes at its lower end for every even half-length $n$. A single $C_{2n}$ has a circuit of size $5n/2+1$, using one AND on each input-output path. Combined with the lower bound above, this gives an exact formula for every number $k$ of identical cycles of length $2n\ge6$. The answer is $5nk/2+1$ if $n$ is even and $k$ is odd, and $2nk-1+\lceil nk/2\rceil$ otherwise. [Updated proof and construction](https://github.com/Fabnil/pequalnp-proofs/blob/faaccf59a6f02c3b82e6b755df97a87c72519fa0/research/crown-bounds/cycle-promise.md)

For $C_{12}$, write row $R_i$ as adjacent to $C_i,C_{i+1}$ modulo six. Set $P=R_3\lor C_0$, $Q=R_5\lor C_3$, and $T=R_4\lor C_1$. The four products at the output are

$$
(P\land Q)
\lor ((R_0\lor C_4)\land(P\lor T))
\lor ((R_1\lor C_5)\land(T\lor C_2))
\lor ((R_2\lor C_5)\land(Q\lor C_2)).
$$

This uses 16 gates including the shared ORs. For $n=2r$ the same pattern uses $r$ shared ORs, $2r$ factor ORs, $r+1$ ANDs and $r$ output ORs. The Lean generator has a symbolic size proof and checks all promised cells for $C_{12}$ at size 16 and $C_{16}$ at size 21. [Lean generator and checks](https://github.com/Fabnil/pequalnp-proofs/blob/faaccf59a6f02c3b82e6b755df97a87c72519fa0/research/crown-bounds/CyclePromise.lean#L60)
