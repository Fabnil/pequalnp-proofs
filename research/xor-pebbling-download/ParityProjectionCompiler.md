# Exact one-bit parity masks for fixed pyramid configurations

Let $F(x,w)$ be a 3-CNF on $k$ inputs and $\ell$ witness variables, and put $n=k+\ell$. Use the two-bit XOR pebbling contradiction on a pyramid of height $H=n+3$. A vertex $v$ has raw bits $v_0,v_1$ and parity $p_v=v_0\mathbin{\oplus}v_1$. The bottom-left vertex $a$ is the control. Place the data blocks on the bottom row at columns $2,\ldots,n+1$. Let $A=(a_0\lor a_1)$ be the source expansion to be downloaded.

**Theorem.** In polynomial time one can construct a configuration $C_F$ of at most $|F|+k$ clauses of width at most four, prepared by ordinary resolution and erasure of width at most six, without downloading $A$. The preparation takes $O((n+1)^2+|F|)$ steps and clause space $|C_F|+O(n+1)$. Every parity vector extends $C_F$. On **every** parity vector $p$ after the first download of $A$,

$$
\operatorname{Ext}_{C_F\cup\{A\}}(p)
= p_a\ \lor\ \bigl[\exists w\ F(p_{x_1},\ldots,p_{x_k},w)\bigr].
$$

For $p_a=0$ every lift gives a witness at its designated first coordinates. Every satisfying witness lifts to exactly $2^{N-1-k-\ell}$ assignments for that vector, where $N$ is the number of pyramid vertices. In particular all other parity coordinates, including the sink, are unrestricted. If a verifier is compiled to $F$ using functional gate constraints, the auxiliary gate values are unique for each input and original witness.

The preparation uses the two negative sink axioms temporarily. They allow every retained clause to omit both sink bits. This is the change from the row-by-row construction in [DerivedPyramid.md](DerivedPyramid.md).

## Transport of a signed bit

Index row $r$ from $0$ to $H-r$, with parents of a child at column $j$ in the preceding row at $j,j+1$. Let $\gamma=\neg a_0$. The pyramid's left boundary is exactly the cone of $a$. Write

$$
Q_v^+=(v_0\lor v_1),\qquad Q_v^-=(\neg v_0\lor\neg v_1).
$$

First prepare both signs of $Q_v$ at exterior vertices (positive columns) and both signs of $\gamma\lor Q_v$ on the later left boundary. Exterior inheritance uses ordinary parent parity premises. At the first boundary child use only $Q_a^-=(\gamma\lor\neg a_1)$, retaining $\gamma$ when resolving on $a_1$. At later boundary children use the guarded left parent and the unguarded right parent. These are the partner resolutions and sign cancellations from [the guarded gate construction](DerivedPyramid.md#gate-clauses-by-ordinary-resolution). An expanded internal axiom has width six. A partner resolution removes one literal and adds at most the one extra guard. Sign cancellations shorten the clauses.

Fix a signed literal $\ell$ on either coordinate of a data source. For each of the two endpoints $(H-2,1)$ and $(H-2,2)$, derive both signs of $Q\lor\ell$ along an exterior path. For a source at column $j_0$ and endpoint column $j$, use column $\max(j,j_0-r)$ at row $r$. It starts at $j_0$, finishes at $j$, and decreases by zero or one per row. Each column and both parents at every hop are in the pyramid and outside the left boundary. At the first hop retain $\ell$ by resolving the **other** coordinate of its source, then cancel just the other parent's signs. On later hops $\ell$ belongs to a strictly earlier row. Resolve both partners, then both first-bit signs, using the transported premise on the selected parent and ordinary parity premises on the other parent. The two output premises keep $\ell$ and nothing else besides the new parity pair. These derivations have width at most six.

This yields an exterior bank with both signs at each endpoint for every signed data literal needed by the formula or the input anchors. All steps are determined by the positions and signs of the literals.

## Eliminating the sink before joining the payloads

Let $h=(H,0)$ be the sink, $u=(H-1,0)$ its left parent, and $v=(H-1,1)$ its right parent. To produce a guarded clause for $D=\ell_1\lor\ell_2\lor\ell_3$, do the following.

1. At $v$, combine the exterior premises carrying $\ell_1$ and $\ell_2$ from columns $1,2$ of row $H-2$. This gives both signs of $Q_v\lor\ell_1\lor\ell_2$. Each partner resolution adds one literal and removes one.
2. At $u$, use the ordinary boundary premise carrying $\gamma$ and the exterior premise carrying $\ell_3$ at column $1$ of row $H-2$. This gives both signs of $Q_u\lor\gamma\lor\ell_3$. The third literal enters the boundary only at this step, so each partner resolution again adds at most one literal.
3. For each of the four parent sign combinations, let $B$ be the disjunction of the two raw parent patterns in the expanded sink axiom. Its variants give the axioms $B\lor h_0\lor h_1$ and $B\lor\neg h_0\lor\neg h_1$. Download the two negative sink axioms $h_0\lor\neg h_1$ and $\neg h_0\lor h_1$. Resolve on $h_1$ in the appropriate pairs to get $B\lor h_0$ and $B\lor\neg h_0$, and cancel $h_0$ to obtain $B$. These widths are at most $6,5,4$.
4. On each resulting head-free $B$, strip the parent partner literals against the premises from steps 1 and 2. The two guard sets have size at most two each. The intermediate clauses have width at most five and six, respectively. Cancel the two remaining parent signs to get exactly $\gamma\lor D$.

For a shorter $D$, omit the extra literal by using the appropriate ordinary parity premise at that endpoint. This includes an empty clause. The same construction gives the anchor $\gamma\lor\neg x_1$ for each input vertex $x$. The negative sink expansions and all other temporary clauses are erased. The retained configuration consists of the guarded formula clauses on first coordinates and the input anchors on second coordinates.

Scan the ordinary parity premises of the pyramid one row at a time. Maintain at most two adjacent rows and a transport pair per required literal and endpoint. There are $O(n+1)$ such pairs per row and each local derivation has a bounded number of steps. At the top keep the ordinary premises needed for the final combination, the exterior bank, and $O(1)$ live temporary clauses while emitting each target. The number of axiom downloads, resolutions and erasures is $O(H^2+|F|+k)$. The schedule at source $a$ uses only $Q_a^-$.

## Exact response and witnesses

Before the download choose $a_0=0$ for any requested $p_a$, then freely rephase partners to obtain the other requested parities. The guard satisfies every clause of $C_F$. If $p_a=1$ the same choice gives $a_1=1$ and satisfies $A$ as well.

If $p_a=0$, satisfying $A$ forces $(a_0,a_1)=(1,1)$, so $\gamma$ is false. The anchors force $x_1=0$, hence $x_0=p_x$ at each designated input. The first coordinates of the witness vertices satisfy $F(p_x,w)$ by the retained clauses. Conversely, given such a witness set the control to $11$, the input second bits to zero and the witness first bits as prescribed. At any fixed parity a first bit fixes its partner uniquely. Every other vertex has two choices, including the erased sink. This gives the formula and the stated multiplicity.

For a concrete one-input pin, height one suffices. Let the bottom vertices be $a,x$ and the sink $h$. Use the two expanded internal axioms with common parent part $B=(\neg a_0\lor a_1\lor x_0\lor\neg x_1)$. Erase the sink by step 3 above. Resolve $B$ against $Q_a^-$ on $a_1$ and against $Q_x^-$ on $x_0$ to retain just $\neg a_0\lor\neg x_1$. In the fiber above any $p$, write the first bits as $(\alpha,\xi,\eta)$ at $(a,x,h)$. Before $A$, the fiber consists of $\alpha=0$ with $\xi,\eta$ arbitrary, and $\alpha=1,\xi=p_x$ with $\eta$ arbitrary. After the download the first part is allowed exactly when $p_a=1$. Thus the size is six before, and six or two after according as $p_a=1$ or $p_a=0$. This gives a pin for both sink parities by an ordinary width-six derivation.

## Uniform queries, circuits, and counting

For a language in NP, take the circuit of its polynomial-time verifier at each input length, with the query on free inputs. Use gate constraints to make a 3-CNF $F_n(x,w)$ with existential gate values and a required accepting output. This gives one uniformly constructible configuration, pyramid and axiom per input length. To query a particular word, vary only the designated parity bits. The configuration and the positions of its inputs can be prepared before receiving a query.

Let $f(x)=\exists w\,F(x,w)$ and $H(p)=\operatorname{Ext}_{C_F\cup\{A\}}(p)$. A circuit for $f$ gives one for $H$ with one additional OR. A circuit for $H$ gives one for $f$ by setting $p_a=0$ and fixing the unused parity bits. For bounded-fan-in AND/OR/NOT circuits these restrictions preserve any positive gate budget.

For a circuit for $H$ with error $\varepsilon$ under uniform $p$, condition on $p_a=0$. The error on this slice is at most $2\varepsilon$. Averaging over the other unused parities gives one fixed auxiliary assignment with average error at most $2\varepsilon$ on $x$. Conversely OR-ing a circuit for $f$ with $p_a$ halves its error under uniform $p$. The hardness-preserving slice fills the entire half where a first download of $A$ can affect feasibility. On the other half $A$ is satisfied by every lift.

For example, parity has a linear-size verifier with uniquely determined gate values. In this example a polynomial-size fixed-depth AND/OR circuit for $H$ has uniform error at least $1/4-o(1)$ by the parity correlation bound. The constant-one circuit attains $1/4$ exactly. For the exact model, take a linear-size MOD$_3$ verifier. Restricting its projection to $p_a=0$ transfers the fixed-depth AND/OR/MOD$_2$ size lower bound. Both families have height $O(k)$ and $O(k)$ retained clauses. [Håstad on parity correlation](https://epubs.siam.org/doi/10.1137/120897432) · [Smolensky on MOD gates](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf)

At $p_a=0$, dividing the number of lifts by $2^{N-1-k-\ell}$ recovers the number of satisfying witnesses. Before the download the fiber count is that number of lifts plus $2^{N-1}$, contributed by $a_0=0$. The number of distinct parity vectors in the updated image is $2^{N-1}+2^{N-1-k}|\{x:\exists w\,F(x,w)\}|$. This counts accepted inputs, while a single post-download fiber counts witnesses for its fixed input.

## Finding a lift and updating allowed values

Any circuit that selects a valid raw lift on feasible parity queries gives a witness selector for $F$. Fix $p_a=0$ and all auxiliary parities, then read the first bits of the designated witness vertices. Conversely a witness selector supplies such lifts by setting the controlled first bits and computing each partner from its parity. This uses only linear additional gates in the number of vertices for rephasing and for the $p_a=1$ case.

This holds even when the decision function is constant. Use a total verifier forcing a distinguished witness bit $s$ to be $\operatorname{PARITY}(x)$, with gate-value variables. Every parity vector extends after the download. At $p_a=0$ every legal lift's first bit at the fixed vertex $s$ computes parity. Thus an exact fixed-depth AND/OR circuit for a lift selector inherits the parity size lower bound on the $k$ query bits, with $O(k)$ retained clauses.

There is a separate hardness for a unary allowed-value query, even with both parity images and the whole old unary summary fixed. For any $F(x,w)$, compile $\neg s\lor F(x,w)$ to 3-CNF with functional auxiliary gates and use the same construction. Here $s$ is a witness bit. Both parity images are full because $s=0$ always allows a witness. Before the download, at every $p$ the value $a_0=0$ frees every other first bit, and $a_0=1$ extends by choosing $s=0$. Thus all old first-bit unary allowed-value sets are $\{0,1\}$. After the download and at $p_a=0$, the value $1$ is allowed at $s_0$ exactly when $\exists w\,F(p_x,w)$. Taking a fixed SAT verifier gives NP-hardness for this single new unary entry even with the full old unary summary. The argument concerns sets of allowed values.

## Lean scope and literature

- [`SharedTail.lean`](SharedTail.lean) checks exact sink elimination using the project's resolution rule, the local width estimates, and the all-parity formula and witness interpretation for the retained clauses.
- [`PyramidTransport.lean`](PyramidTransport.lean) checks the exterior paths, the left boundary, and the last parent incidences.
- [`HeightOnePin.lean`](HeightOnePin.lean) builds the complete six-axiom, five-resolution height-one certificate, excluding the designated source axiom throughout, and checks what the retained clause forces after the download.

The global transport schedule and resource bounds, fiber counts, uniform circuit reductions, and unary-summary application are proved in the text. The pebbling literature uses semantic projection to transfer refutation space. Here the projection predicate and its lift relation encode a verifier in a reachable configuration of a fixed pyramid. [Nordström's survey](https://lmcs.episciences.org/1111/pdf#page=47)

## Uniform queries, circuits, and counting

For a language in NP, take the circuit of its polynomial-time verifier at each input length, with the query on free inputs. Use gate constraints to make a 3-CNF $F_n(x,w)$ with existential gate values and a required accepting output. This gives one uniformly constructible configuration, pyramid and axiom per input length. To query a particular word, vary only the designated parity bits. The configuration and the positions of its inputs can be prepared before receiving a query.

Let $f(x)=\exists w\,F(x,w)$ and $H(p)=\operatorname{Ext}_{C_F\cup\{A\}}(p)$. A circuit for $f$ gives one for $H$ with one additional OR. A circuit for $H$ gives one for $f$ by setting $p_a=0$ and fixing the unused parity bits. For bounded-fan-in AND/OR/NOT circuits these restrictions preserve any positive gate budget.

For a circuit for $H$ with error $\varepsilon$ under uniform $p$, condition on $p_a=0$. The error on this slice is at most $2\varepsilon$. Averaging over the other unused parities gives one fixed nuisance assignment with average error at most $2\varepsilon$ on $x$. Conversely OR-ing a circuit for $f$ with $p_a$ halves its error under uniform $p$. The hardness-preserving slice fills the entire half where a first download of $A$ can affect feasibility. On the other half $A$ is satisfied by every lift.

For example, parity has a linear-size verifier with uniquely determined gate values. In this example a polynomial-size fixed-depth AND/OR circuit for $H$ has uniform error at least $1/4-o(1)$ by the parity correlation bound. The constant-one circuit attains $1/4$ exactly. For the exact model, take a linear-size MOD$_3$ verifier. Restricting its projection to $p_a=0$ transfers the fixed-depth AND/OR/MOD$_2$ size lower bound. Both families have height $O(k)$ and $O(k)$ retained clauses. [Håstad on parity correlation](https://epubs.siam.org/doi/10.1137/120897432) · [Smolensky on MOD gates](https://people.cs.umass.edu/~immerman/cs601/Smolensky.pdf)

At $p_a=0$, dividing the number of lifts by $2^{N-1-k-\ell}$ recovers the number of satisfying witnesses. Before the download the fiber count is that number of lifts plus $2^{N-1}$, contributed by $a_0=0$. The number of distinct parity vectors in the updated image is $2^{N-1}+2^{N-1-k}|\{x:\exists w\,F(x,w)\}|$. This counts accepted inputs, while a single post-download fiber counts witnesses for its fixed input.

## Finding a lift and updating allowed values

Any circuit that selects a valid raw lift on feasible parity queries gives a witness selector for $F$. Fix $p_a=0$ and all auxiliary parities, then read the first bits of the designated witness vertices. Conversely a witness selector supplies such lifts by setting the controlled first bits and computing each partner from its parity. This uses only linear additional gates in the number of vertices for rephasing and for the $p_a=1$ case.

This holds even when the decision function is constant. Use a total verifier forcing a distinguished witness bit $s$ to be $\operatorname{PARITY}(x)$, with gate-value variables. Every parity vector extends after the download. At $p_a=0$ every legal lift's first bit at the fixed vertex $s$ computes parity. Thus an exact fixed-depth AND/OR circuit for a lift selector inherits the parity size lower bound on the $k$ query bits, with $O(k)$ retained clauses.

There is a separate hardness for a unary allowed-value query, even with both parity images and the whole old unary summary fixed. For any $F(x,w)$, compile $\neg s\lor F(x,w)$ to 3-CNF with functional auxiliary gates and use the same construction. Here $s$ is a witness bit. Both parity images are full because $s=0$ always allows a witness. Before the download, at every $p$ the value $a_0=0$ frees every other first bit, and $a_0=1$ extends by choosing $s=0$. Thus all old first-bit unary allowed-value sets are $\{0,1\}$. After the download and at $p_a=0$, the value $1$ is allowed at $s_0$ exactly when $\exists w\,F(p_x,w)$. Taking a fixed SAT verifier gives NP-hardness for this single new unary entry even with the full old unary summary. The argument concerns sets of allowed values.

## Lean scope and literature

- [`SharedTail.lean`](SharedTail.lean) checks exact sink elimination using the project's resolution rule, the local width estimates, and the all-parity formula and witness interpretation for the retained clauses.
- [`PyramidTransport.lean`](PyramidTransport.lean) checks the exterior paths, the left boundary, and the last parent incidences.
- [`HeightOnePin.lean`](HeightOnePin.lean) builds the complete six-axiom, five-resolution height-one certificate, excluding the designated source axiom throughout, and checks what the retained clause forces after the download.

The global transport schedule and resource bounds, fiber counts, uniform circuit reductions, and unary-summary application are proved in the text. The pebbling literature uses semantic projection to transfer refutation space. Here the projection predicate and its lift relation encode a verifier in a reachable configuration of a fixed pyramid. [Nordström's survey](https://lmcs.episciences.org/1111/pdf#page=47)
