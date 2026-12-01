# The P versus NP boundary for ordered two-bit transitions

Consider succinct layered graphs on the four states $0<1<2<3$, encoded by two bits. Every edge is the graph of a total nondecreasing function on this numerical order. The transitions can vary with the binary layer index, and the horizon is given in binary. A single polynomial bound on indexed coherent cut size for all safe graphs in this class is equivalent to $\mathrm{NP}\subseteq\mathrm{P/poly}$. A polynomial-time compiler producing indexed cuts on safe inputs exists exactly when $\mathrm{P}=\mathrm{NP}$. The lower implications already hold with complementary endpoint predicates reading the high state bit and an alphabet of six fixed updates.

The order here is the total order of the represented integers. For example, an update can map $2=10_2$ to $1=01_2$. No bitwise monotonicity or gate-basis restriction on the Boolean circuit specifying the update is assumed. The gate and arity bound concerns ordinary bounded-fan-in Boolean circuits computing the indexed cuts.

## Upper bound for exponentially many layers

All nondecreasing endomaps of the fixed four-element chain form a finite monoid under composition. Each orbit under iteration of any one endomap is nondecreasing or nonincreasing, according to its first step. An equality along an orbit is permanent. Consequently the fourth and fifth powers of every map are equal. The same holds for every element of the composition monoid, which is therefore aperiodic. [Lean proof of stationary powers for any finite chain](OrderedTransitionMonoid.lean)

Regard each update as a letter of a fixed finite alphabet. For every element of this monoid the language of update words with that product is recognized by the monoid. Schützenberger's theorem gives a fixed star-free expression for each such language. Its membership test on a succinct word segment $[a,b)$ can be expressed using a fixed number of quantifiers over binary indices. For a letter test, check $b=a+1$ and evaluate the update at $a$ on the four states. The empty word test is $a=b$. Boolean operations on expressions give Boolean operations on tests. For a concatenation, existentially choose a split $c$ between $a$ and $b$ and test the two factors on $[a,c)$ and $[c,b)$. Expression complement means negating the whole interval test. The expressions and their quantifier bounds depend only on the fixed monoid. Binary split indices and circuit evaluations have polynomial length and time in the graph description size. [Schützenberger, *On Finite Monoids Having Only Trivial Subgroups*](https://www-igm.univ-mlv.fr/~berstel/Mps/Oeuvres-Completes/tome06.pdf#page=58)

It follows that the language of tuples $(G,t,q)$ with $q$ exactly reachable at layer $t$ from a start is in $\mathrm{PH}$. Compute the prefix product via the monoid tests and check whether it maps any of the four accepted starts to $q$. Invalid index encodings can be rejected. To give a total extension outside the update promise, interpret an invalid local update table as identity. The reachability labels form a coherent cut whenever $G$ is safe.

If $\mathrm{NP}\subseteq\mathrm{P/poly}$, then every fixed level of $\mathrm{PH}$ lies in $\mathrm{P/poly}$. Indeed, if $R(x,y)$ has a polynomial-size circuit family and the witness length is polynomial, then evaluating $\exists y\,R(x,y)$ reduces to SAT after hardwiring $x$ into the verifier circuit. At length $n$, the verifier circuit description can be hardwired into the reduction circuit, along with the polynomial-size SAT circuit for the appropriate padded query length. Universal quantification follows by complement, and a fixed number of rounds preserves a polynomial bound. Apply this to the single tuple language above and hardwire each $G$ to obtain one polynomial valid for all safe graph descriptions. The description size includes the edge and endpoint circuits, their declared arities, and binary horizon. If $\mathrm{P}=\mathrm{NP}$ then the same tuple language is in $\mathrm{P}$, and a uniform polynomial-time circuit compiler follows by circuitizing its decider and hardwiring $G$.

## Lower bound from a forced witness probe

Fix a language $H\in\mathrm{NP}$ with a deterministic polynomial-time verifier $V(x,y)$ using witnesses of length $p(n)$ for inputs of length $n$. Write a total state update as the tuple of its four outputs on inputs $0,1,2,3$. Use the six maps

$$
\begin{array}{c|c}
\text{identity }I &(0,1,2,3)\\
\text{entry }J &(0,0,2,2)\\
\text{set }T &(1,1,3,3)\\
\text{probe }K &(0,1,1,3)\\
\text{clear }U &(0,0,2,3)\\
\text{exit }Z &(0,2,2,2).
\end{array}
$$

For each $n$-bit $x$, its block consists of the following operations in order.

1. Apply $J$, which normalizes the two low states to 0 and the two high states to 2.
2. Scan all witnesses. At position $y$ apply $T$ if $V(x,y)=1$ and $I$ otherwise.
3. Apply $K$. The subsequent layer is the probe.
4. Scan the same witnesses. At position $y$ apply $U$ if $V(x,y)=1$ and $I$ otherwise.
5. Apply $Z$.

The two traces from states 0 and 2 are enough to evaluate the block after normalization. If there is no witness, their states at the probe are $(0,1)$, unchanged by the second scan. If a witness exists, their states at the probe are $(1,3)$ and the second scan takes them to $(0,3)$. In either case the exit sends the pair to $(0,2)$. Both update scans are idempotent in their respective nonidentity letter, so the computation only depends on whether there is a witness. Each complete block implements $J$ on the entire four-element set. [Finite scan, safe concatenation and forced probe in Lean](OrderedCutBlock.lean)

Choose $M=2^{p(n)+2}$. Pad the first part through step 3 to length $M$, and the second part from the probe through step 5 to length $M$, with identity updates. For definiteness put the padding after $K$ and after $Z$. Make a single graph $G_n$ by concatenating all $2^n$ blocks lexicographically. Thus $L=2^{n+1}M$. The binary edge index splits into the input $x$, one half-bit, and $p(n)+2$ low bits. In the first half the low position 0 uses $J$, positions 1 through $2^{p(n)}$ use the verifier with witness index decreased by 1, and position $2^{p(n)}+1$ uses $K$. For the second half, positions 0 through $2^{p(n)}-1$ use the second verifier scan and position $2^{p(n)}$ uses $Z$. Other positions use $I$. This step circuit is computable in polynomial time and uniformly circuitizable in polynomial size. The description depends only on $n$.

Take starts $A=\{0,1\}$ and forbidden finishes $B=\{2,3\}$. Each block preserves the high bit at its endpoints, so there is no full path from $A$ to $B$. Put $t_x=(2\,\mathrm{value}(x)+1)M$. If a witness exists, $(t_x,1)$ lies on the trajectory from 0, hence every coherent cut accepts it. If no witness exists, $(t_x,1)$ lies on the trajectory from 2, which ends at the forbidden state 2. Acceptance there would propagate to the forbidden finish, so every coherent cut rejects it. Thus every indexed coherent cut $c$ satisfies

$$
  c(t_x,1) = 1[x\in H].
$$

This slice uses a leading zero in the layer arity that includes $L$, the $n$ input bits, a single 1, and $p(n)+2$ trailing zeros. The two state bits are fixed to the encoding of 1. Reusing one constant gate per bit value gives at most two added gates. A polynomial bound on indexed cut size therefore gives $H\in\mathrm{P/poly}$. A polynomial-time compiler on safe descriptions gives $H\in\mathrm P$ by building $G_n$, compiling its cut, and evaluating this slice. SAT supplies a single family sufficient for either lower implication. [Finite shared-constant bound for a varying layer address](IndexedCutReadout.lean)

For this class, a superpolynomial indexed circuit lower bound in the succinct description size would imply $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ and hence $\mathrm{P}\ne\mathrm{NP}$. Proving that no polynomial-time compiler works for all safe instances would also imply $\mathrm{P}\ne\mathrm{NP}$. The lower construction relies on charging one circuit across all indices. Each fixed layer has only two state bits and admits a constant-size label circuit.

## One ordered state bit

On $0<1$, the total nondecreasing updates are identity and the two constant maps. Every safe graph of this kind has an indexed cut using $O(1+\log(L+1))$ gates unconditionally. If the start or finish set is empty, a constant label suffices. Otherwise the finish set is a singleton because every start has a trajectory. With no constant edge, the start set itself is a valid static label. With at least one constant edge, let $j$ be the last such edge. Its output is outside the finish set by safety, and all subsequent edges are identities. Label both states true through layer $j$ and use the complement of the finish set from layer $j+1$ onward. A binary comparison with the fixed threshold $j$ implements this cut.

A uniform polynomial-time compiler already exists here exactly when $\mathrm P=\mathrm{NP}$. For necessity, fix a verifier and build one graph for a given instance $x$. In its first half, apply constant 1 at witness positions $y$ satisfying $V(x,y)$, and identity at the rest. In the second half, use constant 0 at the same witness positions, and identity at the rest. Take starts $\{0\}$ and forbidden finishes $\{1\}$. The sole allowed start ends at 0 in both cases. At the middle, the state 1 is reachable from the start if a witness exists. If there is no witness, the second half is all identities, so this state reaches the forbidden finish. A compiled cut therefore decides $H(x)$ at that single checkpoint. For sufficiency under $\mathrm P=\mathrm{NP}$, the finite-monoid upper bound applies. One can also find the last constant edge with polynomially many queries asking whether a given interval contains one. Each query is in NP because an edge index serves as its witness. This separates the task of finding a small cut from its nonuniform size bound at one state bit.

## Three ordered states suffice

The number of states can be reduced to three by using a third witness scan. On $0<1<2$ start in state 0 and forbid states 1 and 2 at the finish. Normalize by $J=(0,1,1)$ at the entry of every block. For the first scan use $(0,2,2)$ when the verifier accepts. For the next scan use $(1,1,2)$ at accepting positions. At every other position use identity. At the probe the states of the two tracks are $(0,1)$ when no witness exists and $(1,2)$ otherwise. For the last scan use $(0,0,2)$ at accepting positions, and then apply $J$ at the exit. Both cases return to $(0,1)$. Thus the probe at state 1 reports witness existence, and the upper bound still applies to the monoid on this shorter chain. Pad the halves to the same power of two as in the four-state construction. Thus the nonuniform characterization already holds with three states. Two states always have the linear-in-index-width upper bound.
