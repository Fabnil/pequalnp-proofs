# A linear-CNF depth separation for calibrated circuit triples

For every $b\ge 1$ there is an explicit width-five CNF $f_b$ on an odd number $N=\Theta(b)$ of bits, with $O(N)$ clauses. Its arity has the critical shape $N=6K-1$, $K=2^t-1$. There are three polynomial-size fan-in-two circuits, each using at most $t$ NOTs, that make at most one mistake among them at every input and all agree with $f_b$ at zero. For every fixed $d\ge 2$, any triple with these properties whose circuits have AND/OR depth at most $d$ satisfies

$$
  \text{total gates}\ \ge\ \exp\!\left(\Omega_d\big((N/\log N)^{1/(d-1)}\big)\right).
$$

This uses unbounded fan-in AND/OR and unary NOT, with each NOT counted in the per-circuit budget, including a NOT applied directly to a raw input. Constants are allowed. Depth here counts AND/OR gates on a path. For $d\le1$, no calibrated triple has all three circuits of depth at most $d$ for sufficiently large $b$, regardless of size. The parity lower bound used below is for ordinary circuits with input literals. It applies after an explicit conversion of the selected readout circuit.

## Six edges whose coherent cuts compute parity

Let $\chi(z)=1[\sum_{j=1}^b z_j\text{ is even}]$, and write $P=\{z:\chi(z)=1\}$, $Q=\{z:\chi(z)=0\}$. For $u\in\{0,1\}$, the verifier $C_u(z,p)$ consists of

$$
 p_0=0,\qquad p_j=p_{j-1}\mathbin{\oplus} z_j\quad(1\le j\le b),\qquad p_b=u.
$$

One XOR relation uses four width-three clauses. Thus $C_u$ is a width-three CNF with $4b+2$ clauses and accepts a unique $p$ if and only if $\sum_{j=1}^b z_j\equiv u\pmod 2$. Set $m=4b+2$. This even state width holds two fields, each with a data word and a running-XOR witness. The predicates ignore the unused fields. In particular $\bar z$ denotes the $m$-bit state consisting of $z$ followed by zeros.

All states at layer 0 are starts and all states at layer 6 are forbidden finishes. The six edge predicates are as follows.

| Edge | Constraints |
| --- | --- |
| $0\to1$ | Unconditional. |
| $1\to2$ | The first field at layer 1 holds $(z,p)$ satisfying $C_0$. The first data word at layer 2 equals $z$. |
| $2\to3$ | The first layer-3 field $(a,p)$ satisfies $C_1$. The first data word at layer 2 equals $a$. |
| $3\to4$ | The second layer-3 field $(w,q)$ satisfies $C_0$. The first data word at layer 4 equals $w$. |
| $4\to5$ | The first field at layer 5 holds $(z,p)$ satisfying $C_1$. The first data word at layer 4 equals $z$. |
| $5\to6$ | Unconditional. |

Equality of the data fields uses two binary clauses per coordinate. Each edge is a width-three CNF with $O(b)$ clauses. A full path is impossible because a path through layer 2 from the start coming out of edge $1\to2$ has data in $P$, whereas $2\to3$ requires data in $Q$.

A graph cut is a sequence of labels $c_i$ with $c_0=1$, $c_6=0$, and $c_i(x)\le c_{i+1}(y)$ on every edge. Every such cut has

$$
 c_2(\bar z)=1\ (z\in P),\qquad c_4(\bar z)=0\ (z\in Q),\qquad
 c_2(\bar a)\le c_4(\bar b')\ (a\in Q,\ b'\in P).
$$

The third relation follows by filling both witness fields of one layer-3 state and using its incoming and outgoing edge. Therefore $c_2(\bar z)=\chi(z)$ on all $z$ if $c_2$ rejects every padded $Q$ word. If it accepts any padded $Q$ word, then $c_4(\bar z)=\chi(z)$ for every $z$. This selection of layer 2 or 4 for a fixed cut is nonuniform. An ordinary cut of total size $O(b)$ is explicit. Take $c_0=c_1=1$, $c_2(x)=c_4(x)=\chi(x_1,\ldots,x_b)$, and $c_3=c_5=c_6=0$.

## An even-subset rail target of width five

Use seven banks $B_i$, $0\le i\le 6$, each with $m$ pairs of raw rail bits. A rail pair can be empty $00$, one-hot $01$ or $10$, or full $11$. A one-hot pair encodes its positive rail. The $2m\cdot7=14m$ rail inputs are accompanied by padding. Choose the smallest $t$ for which $N=6(2^t-1)-1\ge 14m$. We have $14m+1\le N\le 28m+5$ because the critical arities are odd and consecutive ones satisfy $N_t=2N_{t-1}+7$. Write $p=N-14m$. This is positive and odd. Pair the first $p-1$ padding bits and force the single last bit to zero in the CNF.

Within each bank group the $m$ rail pairs into chunks of two pairs. A structural clause block requires the two pairs of each chunk to have the same status (empty, one-hot, or full). Equate their ORs and their ANDs. Each equality of these two-input operations is enforced by a constant number of clauses of width at most three. For a chunk whose first pair has bits $a,b'$, call $a\lor b'$ its activation indicator and $a\land b'$ its retirement indicator. Its raw weight, when the status clauses hold, is twice the sum of its indicators. Require the two bits in each padding pair to be equal and use either bit as its sole indicator.

List the events in this order. Each event is represented by the corresponding indicator, with no extra variable.

1. Activate the chunks of $B_0$ in order.
2. For $i=0,\ldots,5$, activate the chunks of $B_{i+1}$ in order and then retire the chunks of $B_i$ in order.
3. Retire the chunks of $B_6$ in order and then fill the padding pairs in order.

The indicators $\theta_1,\ldots,\theta_J$, $J=(N-1)/2$, must have prefix form. Require $\theta_{j+1}\Rightarrow\theta_j$ for each consecutive pair. As each indicator reads at most two raw bits, each implication is a CNF of bounded size and width at most four. A prefix of length $k$ has weight exactly $2k$. Conversely its prescribed statuses have this weight for every choice of the live rails. Each earlier chunk remains full after its retirement and each not-yet-active chunk remains empty. Within a bank the successive events fix the order of the affected chunks.

At weight $s_i=(2i+1)m$, the shape is the canonical word $Y_i(x)$, with all earlier banks full, bank $i$ one-hot encoding $x$, and all other coordinates zero. At weight $e_i=(2i+2)m$, both banks $i,i+1$ are entirely one-hot. This is the point between the last activation in $B_{i+1}$ and the first retirement in $B_i$, so the indicators around the checkpoint are $a\lor b'$ and $c\land d'$ respectively. At the checkpoint impose the edge $E_i$ on the two live banks, reading each positive rail as the encoded bit. For every clause $C$ of $E_i$ use the guard

$$
 \neg(a\lor b')\ \lor\ (c\land d')\ \lor\ C.
$$

The guard is equivalent to the conjunction of the four clauses $C\lor\neg x\lor y$, one for each $x\in\{a,b'\}$ and $y\in\{c,d'\}$. This follows by distributing the two conjunctions in $(\neg a\land\neg b')\lor(c\land d')\lor C$. The width is at most five. The first and last states need no guarded checks since the start and finish predicates are constant true. The full conjunction of structural clauses and guarded edge clauses is $f_b$. Its size counts $O(N)$ clauses of width at most five, where all clauses are determined by the event order and the six verifier formulas. No counting gates or extra certificate inputs besides the rail state banks are needed to evaluate this CNF. In the model with input literals it has depth two and $O(N)$ wires. On the raw AND/OR/NOT basis, the primary-input negations add at most $N$ gates.

[The Lean target](./EvenRailTarget.lean) uses the same coordinate order and compares each pair count with a fixed template. Its templates are obtained by filling one rail pair at a time, with stutters on unchanged pairs. Every activation and retirement starts at an even weight because $m$ is even. At even weight the schedule has filled a whole number of the two-pair chunks, so its templates are exactly the structural prefixes above. After the last retirement the same argument applies to the padding pairs, with the last single bit still zero. On these templates the live-bank conditions hold by construction, and the applicable checks are precisely the guarded edges.

The support of $f_b$ consists exactly of the structurally legal even words satisfying the applicable edge predicate, and includes every $Y_i(x)$. The bottom word is in its support. At odd weight $f_b=0$, including the all-one word. Call a cube word a parity vertex if $f_b(X)=1[|X|\text{ even}]$, where $|X|$ is the number of ones. Thus all odd words and exactly the accepted even words are parity vertices. A parity edge adds one bit between two such vertices. A parity cut is a Boolean labeling of the cube that takes 1 at the bottom, 0 at the top, and is nondecreasing along every parity edge.

Every full parity path would visit all seven canonical state shapes and all six transition shapes, since all these weights are even. Comparable one-hot encodings of the same bank agree on every rail. The states at a transition must therefore be those encoded by the neighboring canonical states on the path, and the guard forces the original edge. Conversely, an original path supplies the word choices at each activation, and the sequence of events builds a parity path. Each event sets exactly two bits. Both even endpoints are accepted and either one-bit intermediate is odd, hence a parity vertex. Set the final single padding bit to enter the all-one word. In this construction the original graph has no full path. Also, $3K$ drops of $f_b$ on an increasing chain would require $6K$ different vertices in alternating order, starting with a 1 and ending with a 0. There are at most $N+1=6K$ vertices in any chain, so they would form a full parity path. The target thus has at most $3K-1$ drops on every chain.

For any edge $E_i(x,y)$, the same event construction gives a parity path from $Y_i(x)$ through the accepted transition word to $Y_{i+1}(y)$. Each $Y_0(x)$ is reachable from the bottom and each $Y_6(x)$ reaches the top. Restriction of any parity cut to $c_i(x)=c(Y_i(x))$ is therefore a graph cut. In particular the two formulas $c(Y_2(\bar z))$ and $c(Y_4(\bar z))$ include an exact computation of $\chi(z)$.

## Ordinary polynomial-size calibrated triples

The explicit graph cut lifts to a polynomial-size parity cut. Label every accepted even word below $s_0$ by 1 and every accepted even word above $s_6$ by 0. In between, evaluate $c_i$ on the active live bank. It is bank 0 before $e_0$ and switches from $i$ to $i+1$ at $e_i$, using the new bank at the transition itself. For two comparable accepted even words two weights apart, the label is nondecreasing. Within a segment the active bank stays one-hot and fixed. At a switch the later word verifies the edge and has the same old decoded state as the preceding word. At the start and finish the constant endpoint labels ensure the implication. The separations between consecutive relevant weights are at least $m\ge 6$, so a two-unit step checks at most one boundary.

Denote this even classification by $c_{\rm ev}$, arbitrarily extended off its intended domain. The relevant event indicators implement the stage guards, and each $c_i$ has $O(b)$ fan-in-two gates, so $c_{\rm ev}$ has $O(N)$ gates. For odd $X$ set $c(X)=1$ if and only if some predecessor $U=X-e_j$ satisfies $f_b(U)=c_{\rm ev}(U)=1$. For even accepted $X$ use $c_{\rm ev}$, and set the remaining even labels to zero. The gate list can directly implement this rule using $N$ copies of the predicate $f_b\land c_{\rm ev}$ with one raw input fixed to zero and a mark test $X_j=1$ per copy. Include one unmodified copy for the even accepted words. No parity test is required because $f_b$ is zero on odd words. The resulting ordinary fan-in-two gate count is $O(N^2)$. An edge from an accepted even word of label 1 forces its odd successor to have label 1. If an odd vertex has label 1 and has an accepted even successor, transitivity from a certifying even predecessor gives a two-unit comparable pair and forces the same label on the successor. The top has label 0 because every even predecessor of the top has weight $N-1>s_6$. This verifies the entire cut, including odd vertices outside all intended rail paths.

For this cut set

$$
 \sigma(X)=
 \begin{cases}
 |X|+1&\text{if }X\text{ is a parity vertex and }c(X)=1,\\
 |X|-1&\text{if }X\text{ is a parity vertex and }c(X)=0,\\
 |X|&\text{otherwise}.
 \end{cases}
$$

The bottom and top cut values make $0\le \sigma\le N$, with $\sigma(0)=1$. Its parity is $f_b$. On a unit ascent the only risk of a decrease is when both endpoints are parity vertices and the cut falls, which the cut forbids. As any comparable pair lies on a sequence of unit ascents in the full cube, $\sigma$ is monotone. Each threshold $[k\le\sigma]$ is fixed below weight $k-1$ and above weight $k$ and has a polynomial-size ordinary circuit using $f_b,c$ and ordinary Hamming-weight comparisons. The verified width-one compiler `monotone_criticalScore_threshold` supplies monotone AND/OR circuits for all these thresholds, using $a=\texttt{bandGateBudget}(N,1,\texttt{criticalCutThresholdBudget}(N,g,h))=O(N^4)$ gates when $g=O(N)$ and $h=O(N^2)$ are the source and cut sizes. Thresholds outside the score range are constants. [Width-one threshold compiler](./CriticalScoreCompiler.lean)

For clarity, the rounded triple can be described numerically. At score $w\in[1,6K-1]$ write $A(w)=\lfloor w/2\rfloor+1[w>1]$ and $B(w)=A(w)+1+(w\bmod2)+1[w=1]$. These are monotone on this range (in particular $B(1)=3$, and $B(w)=\lfloor(w+1)/2\rfloor+2$ for $w>1$). For $j=0,1,2$ the score $H_j(w)=\lfloor(A(w)+j)/3\rfloor+\lfloor(B(w)+j)/3\rfloor$ is monotone and at most $2K+1$. Its parity equals the difference of the same floors, which is a bit because $0\le B-A\le3$. For every integer $v\ge0$, $\sum_{j=0}^2\lfloor(v+j)/3\rfloor=v$. Hence the number of ones over the three bits at $w$ is $1+(w\bmod2)+1[w=1]$. This gives zero mistakes at $w=1$, including the bottom, and exactly one otherwise. The thresholds of each $H_j\circ\sigma$ are thresholds of $\sigma$ or constants. The checked score compiler implements this parity with at most $t$ NOTs because $K+1=2^t$. Its explicit bound for each sample is $(2K+1)a+6K+2=O(N^5)$ fan-in-two gates. [Triple rounding and exact gate budget](./TripleRankRound.lean)

## Low-depth extraction through the actual NOT inputs

Now let $F_1,F_2,F_3$ be any calibrated triple on this target. For each circuit, list the *inputs* to its NOT gates in a topological order, and let $\rho_j(X)$ be the binary integer coded by this list, earliest gate most significant. Removing unused gates is harmless, so take these taps in the respective output cones. Each $\rho_j\in[0,K]$. At comparable $X\le Y$, if the transcripts differ, freeze the outputs of all earlier NOTs at their common values. The subcircuit feeding the first differing NOT is then monotone in the raw input because every upstream NOT output has been frozen. The first differing input bit therefore rises from 0 to 1. If transcripts coincide, freezing all NOT outputs makes the circuit output monotone in the raw input. These arguments give monotonicity of both $\rho_j$ and $\rho_j+F_j$. They use topological order and monotone gates of any fan-in.

Write $A(X)=\sum_j\rho_j(X)$, $B(X)=A(X)+\sum_j F_j(X)$. Across a target drop $f_b(X)=1$, $f_b(Y)=0$ for $X\le Y$, at least two samples are 1 at $X$ and at least two are 0 at $Y$. Their index sets intersect, so one transcript rank strictly increases and $A(Y)>A(X)$. Let

$$
 R(X)=\max\{A(X)-1,0\}.
$$

When $A(X)\ge1$, the rise of $A$ implies the rise of $R$. When $A(X)=0$, use exact bottom calibration. It gives $B(0)=A(0)+3\ge3$. As $B$ is monotone and $\sum_jF_j(Y)\le1$, it follows that $A(Y)\ge2$. Again $R(Y)>R(X)$. In all cases $R$ is monotone and bounded by $3K-1$. Thus $S=2R+f_b$ is monotone with the correct parity and $S\le N$. It induces the parity cut $c(X)=1[|X|+1\le S(X)]$. The bottom passes and the top fails. On a parity edge $S$ changes parity, so monotonicity gives an increase of at least one, which preserves $c=1$.

For $i=2,4$, every raw probe $Y_i(\bar z)$ has fixed positive even weight $s_i$ and is accepted by $f_b$. Hence on that probe,

$$
 c(Y_i(\bar z))=1\!\left[A(Y_i(\bar z))\ge s_i/2+1\right].
$$

One of these two layers computes parity on all $b$ data bits. This readout uses only the original NOT-input taps with a fixed threshold. The literals and constants of the canonical probe give a substitution into each sample DAG. To normalize the resulting taps, compute both signs of every AND/OR gate using De Morgan, and treat each original NOT as an exchange of the signs of its input. A raw input is wired to a signed data literal or constant, and its negation is available as the other literal or constant. This doubles the old AND/OR gates and their incoming wires at most and preserves AND/OR depth. In particular, any signed tap can be computed in depth $d$, with at most $2G$ AND/OR gates and $2W$ wires when $G,W$ denote total sample gate and wire counts. Only the output cone of this tap is needed.

An explicit exact readout of parity is also available. If the combined transcript has $k\le 3t$ bits, append a truth-table DNF for the threshold, with at most $2^k$ terms of length $k$. This gives depth at most $d+2$, gate count at most $2G+2^k+1$, and wire count at most $2W+(k+1)2^k$ in the signed-input model. Here $2^k\le (K+1)^3=O(N^3)$. If alternating consecutive levels are required, flatten edges between like gates, dropping duplicate incidences. In the resulting output cone, a gate's level can be taken as its maximum distance from the output because paths to it all have the same parity. Insert shared unary relays from each signal to all intervening levels, placing input literals on the bottom. For fixed depth $D$ and $u$ gates, literals and constants before normalization, this uses at most $O(Du)$ gates and $O(u^2+Du)$ wires, with the quadratic term allowing for flattened incidences. Depth stays at most $D$. Håstad's exact parity bound yields the separate consequence $G\ge\exp(\Omega_d(N^{1/(d+1)}))$. [Håstad, *Almost Optimal Lower Bounds for Small Depth Circuits*, §2.1 and §4 Theorem 1](https://johanhastad.se/largesmalldepth.pdf)

## The single-tap correlation lower bound

The threshold observation yields a sharper lower bound without inserting the DNF. On the layer computing parity, write the weighted rank sum $A(z)=\sum_v \lambda_v a_v(z)$ using the actual tapped bits $a_v$. Each $\lambda_v$ is a positive power of two, and $0<\sum_v\lambda_v\le 3K$. Put $h=s_i/2+1$ and $y(z)=2\chi(z)-1$. Exact parity readout and integrality give

$$
 y(z)(A(z)-h+1/2)\ge 1/2.
$$

Uniformly over the $b$ data bits, $\mathbb E y=0$. Consequently $\sum_v\lambda_v\mathbb E[y a_v]\ge1/2$. Some individual tap $a_v$ has

$$
 \operatorname{corr}(a_v,\chi)=\mathbb E[y(2a_v-1)]\ge \frac1{3K}.
$$

This is the input signal of one NOT gate in one of the samples. Its signed-literal circuit still has AND/OR depth at most $d$. Håstad's correlation bound for depth $d\ge2$ and size $U$ is $2^{-c_d b/(\log U)^{d-1}}$, for $c_d>0$ depending only on $d$. Under the above normalization the tap has $U\le C_d(G+N+1)$ gates for a depth-dependent constant $C_d$, so

$$
  \bigl(\log(C_d(G+N+1))\bigr)^{d-1}\ge \frac{c_d b}{\log(3K)}.
$$

Since $b=\Theta(N)$ and $K=(N+1)/6$, this proves the stated lower bound. We can take $G$ to be the gate count in the single sample containing the correlated tap. At depth at most one, a normalized tap is a literal, constant, term, or clause. If some data variable is missing its parity correlation vanishes. If all variables occur, the nonconstant term or clause differs from a constant at only one assignment, giving magnitude at most $2^{1-b}$. For large $b$ this is less than $1/(3K)$. If using depth that counts NOT gates as well, each tapped value is followed by its own NOT in the output cone. One can therefore replace $d$ in these depth statements by one less than the total depth cap. [Håstad, *On the Correlation of Parity and Small-Depth Circuits*, §2 and Corollary 3.2](https://www.csc.kth.se/~johanh/paritycorr.pdf)

## A width-two contrast and scope

For a layered graph whose endpoint conditions and edge predicates are all 2-CNF, a safe graph always has coherent layer labels given by 2-CNFs with $O(m^2)$ clauses per layer. The label at layer $i$ is prefix reachability. It is the existential projection onto the layer-$i$ state bits of the conjunction of the start predicate and the first $i$ transition predicates. Existential elimination preserves 2-CNF. To remove a variable $r$, leave clauses without it and replace the clauses containing it with resolvents $(a\lor b')$ for every pair $(r\lor a),(\neg r\lor b')$. Each remainder has size at most one. For any fixed assignment to the other variables, the resolvents are precisely the requirement that the old clauses cannot simultaneously force both values of $r$. Eliminating auxiliary states thus maintains polynomially many distinct clauses and is a polynomial-time construction. Reachability respects every edge, and safety excludes the forbidden endpoints.

The size separation here concerns the calibrated three-sample task on a single-output, linear-size CNF under a logarithmic NOT budget. Sántha and Wilson already established the distinction between bounded-depth and ordinary circuits for limited-negation computation. Kardeş studies exact single-output negation-restricted circuit size without the fixed-depth requirement. Here the fixed-depth lower bound comes from access to a hard graph cut through the actual NOT-input signals, while the ordinary triple for this very CNF is explicit. [Sántha–Wilson, *Limiting Negations in Constant Depth Circuits*](https://epubs.siam.org/doi/10.1137/0222022) · [Kardeş, *Nearly Optimal Negation Bounds for Monotone Boolean Functions*](https://eccc.weizmann.ac.il/report/2026/354/)

## Verification and the budget at arbitrary depth

Lean checks the six-edge 3-CNF graph, the path and cut transfers for the exact even rail target, and the ordinary triple existence with explicit gate budgets. It also checks that any calibrated triple in the project's fan-in-two model has an actual NOT input with correlation at least $1/(3K)$ on a fixed probe layer. The width-five presentation and the passage to unbounded fan-in use the arguments in this note. The last asymptotic step uses Håstad's correlation theorem. [Correlated wire](./EvenRailTap.lean) · [Finite upper bound](./EvenRailDepth.lean) · [3-CNF predicates](./ParityWitnessGraph.lean)

For a family of these rail embeddings with polynomially many layers and polynomial-size edge verifiers, prefix reachability is an NP predicate of the graph description, layer, and queried state. If $P=NP$, its polynomial-time algorithm supplies polynomial-size coherent cuts by hardwiring the graph description. Safety supplies the final rejection condition. The ordinary compiler then yields polynomial-size calibrated triples. An unrestricted-depth lower bound on such a safe family would consequently imply $P\ne NP$. For the parity family above, the explicit cut gives the polynomial upper bound already.

The exact negation budget of the generic triple-to-circuit reduction has a concrete limitation. At critical $N=6K-1$ and $t\ge 2$, Fischer's bound $\lceil\log_2(N+1)\rceil$ is $t+3$. The critical-cut compiler yields an exact circuit with $t+2$ NOTs because $3K\le 2^{t+2}$. A universal conversion to $t+1$ NOTs would fail even with arbitrary circuit size. Indeed, take the parity of the monotone score $\min(|X|+1,N-1)$. Its weight thresholds and the rounding above give small calibrated triples with $t$ NOTs per circuit. The target has $3K-1$ drops along a saturated chain, which exceeds the limit $2^{t+1}-1$ for a $t+1$-NOT exact circuit. Applying the exact lower bound at Fischer's budget minus two therefore requires a family-specific argument. [Width-one exact compiler](./CriticalScoreCompiler.lean) · [Kardeş's exact lower bound](https://eccc.weizmann.ac.il/report/2026/354/)
