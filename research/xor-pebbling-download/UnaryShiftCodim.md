# A codimension lower bound for an ordered jump

Use the unary threshold code $T_j(s)=1[s\ge j]$ for the chain $0\le s<M$, with $1\le j<M$. Take a raw 2-CNF relation with this input and output code and finitely many disjoint XOR pairs. Its phase promise $Q=\{p:Hp=c\}$ has rank $r$ and is independent of the state. A raw lift exists for every state and promised phase, and all such lifts give the same designated output. Assume that one phase $p$ is the identity and another phase $q$ is the truncated increment $s\mapsto\min(s+h,M-1)$, where $h\ge1$ and $2h\le M-1$. Then

$$
r\ge\lceil\log_2(h+1)\rceil.
$$

The other promised phases may have arbitrary total deterministic transitions. The bound applies to flattened serial compositions under state-independent affine phase promises, with possibly different intermediate widths and majority-closed state domains. For a product of promises the total codimension is the sum of the local codimensions. [Composition and double retraction](ReversibleCodim.md)

## A section along the state chain

At the fixed phase $p$, choose a lift of the top state. Start a section with any lift of state zero. At each next state, take the majority of a lift at that state, the previous section lift, and the fixed top lift. Its state remains the next state because the three unary threshold words are nested. It remains at phase $p$ because every pair's equality or disequality is preserved by majority. It is a raw model by majority closure. On any raw coordinate, once the section agrees with the fixed top lift it keeps agreeing for the rest of the chain. Thus each raw bit changes at most once.

At phase $p$ the two rails of any pair change simultaneously, because their XOR is fixed. Let $D_i$ be the set of pairs changing at step $i-1\to i$. These sets are disjoint. For any contiguous threshold interval $A=[a,b]$, the section lifts at states $a-1$ and $b$ differ in the phase pairs $\bigcup_{i\in A}D_i$. Their input and output threshold difference sets both equal $A$, since phase $p$ is the identity.

## Prefix sums of nonzero differences

Choose lifts at phase $q$ of states zero and $h$, and let $E$ be the pairs where those lifts differ. Their input threshold difference set is $B=[1,h]$. Their output threshold difference set is $J=[h+1,2h]$, because the corresponding output states are $h$ and $2h$. Fix any nonempty contiguous $A\subseteq J$ and take the section lifts at $p$ for its endpoints.

For a model $W$ at phase $p$, take majority first with the two $q$ lifts and then with the two $p$ lifts. As in the reversible calculation, the resulting model has the same phase for every such $W$, namely

$$
p+\pi_{\left(\bigcup_{i\in A}D_i\right)\setminus E}(q-p).
$$

Every input threshold becomes independent of $W$ because $A\cap B=\varnothing$. Exactly the output thresholds in $A$ preserve their values from $W$. Choose two lifts at phase $p$ whose states are adjacent across any threshold in $A$. Their double retractions have identical input words and distinct output words. Thus the resulting phase is outside $Q$.

Put $z_i=H\pi_{D_i\setminus E}(q-p)$ for $i\in J$. Because the masks are disjoint, the preceding contradiction gives $\sum_{i\in A}z_i\ne0$ for every nonempty contiguous interval $A\subseteq J$. The $h+1$ prefix sums, including the empty sum, are therefore distinct elements of $\mathbb F_2^r$. This proves the bound. For example, when $d\ge2$, the identity and the jump by $2^{d-1}-1$ on $2^d$ states require rank at least $d-1$ in this unary model, even with unrestricted intermediate widths.

The double-retraction phase identity is checked in Lean. The upward section and distinct-prefix-sum argument above give the application to the unary encoding. [Lean retraction](ReversibleCodim.lean)
