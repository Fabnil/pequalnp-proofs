# One parity-fiber count update with a known old count function

The [one-bit projection compiler](ParityProjectionCompiler.md) gives a prescribed witness count on a fixed updated fiber. Its old fiber already contains that count plus a known bypass count. This section changes the preparation so that the **entire old count function** is computable from the sizes and one parity bit. The selected new count still recovers the number of satisfying witnesses. Both preparations use ordinary width-six resolution on a two-bit XOR pyramid and never download the future source axiom $A=(a_0\lor a_1)$.

## The old and new fibers

Let $F(x,w)$ be a Boolean verifier with $k$ query bits and $\ell$ witness bits. Introduce $b$ deterministic gate-value variables, including the output $g=F(x,w)$, and a bit $q$. Use a 3-CNF $G$ containing exactly the functional gate constraints and the clause $\neg q\lor\neg g$. At fixed input and witness, the $b$ gate values are unique. In addition to the width-three clauses of $G$ on first coordinates, use $\neg x_1$ at each query vertex. Denote this collection of raw clauses by $\mathcal D$.

Choose an interior vertex $j$, and retain the following clauses, using both values of the sign $\sigma$ in each line.

$$
\begin{aligned}
 &Q_j^\sigma\lor D &&(D\in\mathcal D),\\
 &\neg a_0\lor Q_j^\sigma\lor\neg q_0,\qquad
   \neg a_0\lor Q_j^\sigma\lor g_0 .
\end{aligned}
$$

For parity $p_j=1$ all these clauses pass, so before the download the fiber has $2^N$ elements on a pyramid with $N$ vertices. At $p_j=0$ the first line enforces $\mathcal D$. Thus the query first bits are $p_x$. Let $s_F(p_x)=|\{w:F(p_x,w)=1\}|$ and let $\lambda=2^{N-2-k-\ell-b}$ account for all free first bits other than the control, query, witness, evaluator and $q$.

- On the $a_0=0$ branch, each satisfying witness permits one $q$ and each rejecting witness permits two. The count is $\lambda(2^{\ell+1}-s_F(p_x))$.
- On the $a_0=1$ branch, the guarded line requires $q_0=0$ and $g_0=1$. Its count is $\lambda s_F(p_x)$.

Consequently the old count at $p_j=0$ is $2^{N-1-k-b}$ for every parity vector in that slice. This describes the old count function on all parities using only $N,k,b,p_j$. Every old fiber is nonempty. After $A$, if $p_a=p_j=0$, only the $a_0=1$ branch remains and the updated count is $\lambda s_F(p_x)$. Thus an exact count update is #P-hard even with the old count function available by a polynomial-time formula. This holds already for $k=0$, by taking $F$ to test satisfaction of a given 3-CNF on $w$. The reduction can supply the preparation derivation explicitly.

## Ordinary width-six preparation

Use the extreme left source as $a$ and the same ordinary, left-boundary guarded parity premises as in the [projection compiler](ParityProjectionCompiler.md). Take $j=(H-3,2)$, with its two children at $(H-2,1)$ and $(H-2,2)$, merging at the right parent of the actual sink. Put all data vertices on the bottom row starting at column $4$, and take $H$ at least the number of data vertices plus eight. Then all data sources reach the exterior parent positions below $j$ by paths staying at positive columns. The ordinary signed-literal transport there uses unguarded parity premises.

The first line of the retained configuration is obtained by combining three transported literals at $j$. The parent contexts have sizes at most one and two. For each sign at the size-two parent, eliminate the size-one parent first. Resolve its partner bit against the size-one premise for both first-bit signs and cancel its first bit before processing the second parent. The resulting widths are at most $6,5$. Now resolve against the size-two premise (width at most six) and cancel its sign to get $Q_j^\sigma\lor D$. Use ordinary premises where the payload is shorter.

For a fixed sign $\sigma$ and either $z=\neg q_0$ or $z=g_0$, first derive $Q_j^\sigma\lor z$ in the same exterior subpyramid. At the left child of $j$ retain the signed raw literal on $j_0$ using this premise, after eliminating the other parent with ordinary premises. This child carries the two literals consisting of that first coordinate and $z$. At the other child retain the matching signed raw literal on $j_1$ using the ordinary premise $Q_j^\sigma$. The children merge at the sink's right parent, carrying $Q_j^\sigma\lor z$. Use the same order of elimination for the two parent contexts of sizes one and two. At the actual sink, eliminate both head bits with the negative sink axioms before processing the parents. The left boundary supplies $\gamma=\neg a_0$ and the right parent supplies the three literals of $Q_j^\sigma\lor z$. Eliminate the left parent completely first, then the right parent. This gives exactly the corresponding clause in the second line, with width at most six throughout.

Only the displayed target clauses are kept. All derivations use the same exterior transportation, partner resolutions, and sink elimination as the one-bit projection compiler. The count and this placement of the local derivations are mathematical arguments. The local resolution rules are checked in [`SharedTail.lean`](SharedTail.lean) and [`XorPebbleResolution.lean`](XorPebbleResolution.lean).
