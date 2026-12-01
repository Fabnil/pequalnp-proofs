# Coherent layered cuts from binary separators

A universal polynomial bound on finite disjoint verifier pairs is equivalent to a universal polynomial bound on coherent cuts of safe layered graphs of any fixed depth $L\ge 2$. The equivalence already holds for four-edge graphs whose layers each have a constant endpoint separator. It is also equivalent to polynomial-size calibrated triples for the depth-two even-rail subclass of linear-size width-five CNF targets. For growing depth, balanced bisection uses at most $\lceil\log_2 L\rceil$ nested applications of the finite separator bound. A linear separator bound suffices for polynomial-size cuts at all explicitly described lengths. A separator bound $s(\log s)^a$ gives polynomial-size cuts when $\log L=O(\log u/\log\log u)$, where $u$ is the graph's explicit size. These are nonuniform circuit-size statements.

## Finite separator budget and bisection

Layer $i$, $0\le i\le L$, has states $x\in\{0,1\}^m$. Ordinary bounded-fan-in circuits specify allowed starts $A$, forbidden finishes $B$, and edges $E_i(x,y)$ from layer $i$ to $i+1$. Safety means no path from an $A$-state to a $B$-state. A coherent cut consists of circuits $c_i$ satisfying

$$
 A\Longrightarrow c_0,\qquad c_i(x)\land E_i(x,y)\Longrightarrow c_{i+1}(y),
 \qquad c_L\Longrightarrow\neg B.
$$

Include state arities in the size measure. Write $u\ge2$ for a fixed linear bound on the sum of the original gate counts, $(L+1)m$, and $L+1$, with enough constant factor for the conjunctions below. If a single circuit describes the edges by a layer index, $u$ can be measured after writing all $L$ instances. Polynomial claims in the compressed input size then require $L$ polynomially bounded in that size. For a pair $V(z,p),W(z,q)$, define its size as the total gate count and input-bit count, including the witness bits. Write $\operatorname{Sep}(s)$ for the maximum minimum separator gate count over pairs of size at most $s$ whose existential supports are disjoint. This is a nondecreasing finite function. The separator takes only $z$ as input.

Consider an interval $[a,b]$ whose current allowed left boundary is $A'$ and forbidden right boundary is $B'$. At the midpoint $j=\lfloor(a+b)/2\rfloor$ for $b-a\ge2$, define

$$
 \begin{aligned}
 P_j(z)&=\exists\text{ a path from an $A'$-state at $a$ to $z$ at $j$},\\
 Q_j(z)&=\exists\text{ a path from $z$ at $j$ to a $B'$-state at $b$}.
 \end{aligned}
$$

The verifiers guess the missing states and check the associated conjunctions. Their total size is at most $u+|A'|+|B'|$. The supports are disjoint by concatenation and safety. Choose a separator $S_j$ accepting $P_j$ and rejecting $Q_j$. The left child has boundaries $A',\neg S_j$ and is safe because no left-reachable state is rejected by $S_j$. The right child has boundaries $S_j,B'$ and is safe because no state accepted by $S_j$ reaches $B'$. At length one the endpoint labels $A',\neg B'$ already respect the one edge. Applying this rule in both children gives a cut whose labels at the shared midpoint both equal $S_j$. The length-zero case just uses $A$, with safety giving $A\Rightarrow\neg B$.

Taking $u$ large enough for the fixed verifier overhead, set

$$
 T_0=u,\qquad
 T_{j+1}=\max\{T_j,\operatorname{Sep}(u+2T_j)+1\}.
$$

The extra gate negates the new separator when it is the left child's forbidden endpoint. At recursion depth $j$, every boundary circuit has at most $T_j$ gates. In the Lean bound the fixed term is $D=(2L+3)m+2L(e+2)+4$ for an edge budget $e$, and the initial budget is any common bound on the two endpoint circuits. Intervals halve up to rounding, so $h=\lceil\log_2 L\rceil$ rounds suffice for $L\ge1$. There are $L-1$ splits when $L\ge2$. The sum of the layer gate counts is at most $(L+1)(T_h+1)$. A circuit on the layer tag and state that selects the corresponding output costs an additional $O(L(1+\log(L+1)))$ gates.

This is a size bound for ordinary Boolean sequence interpolation. Add $A$ and $B$ as the first and last constraints of the unsatisfiable path conjunction. Each $c_i$ lies between the constraints on the two sides of $x_i$, and the displayed implications are exactly the inductive interpolation requirements. One may insert harmless tautologies to make every $x_i$ bit occur on both sides if a syntactic variable-sharing convention is used. The semantic reduction to repeated binary interpolation is standard. The quantitative statement above uses balanced splits and tracks the size of previously selected boundaries. [Rümmer, Hojjat and Kuncak, *Classifying and Solving Horn Clauses for Verification*, §5.2](https://lara.epfl.ch/~kuncak/papers/RuemmerETAL13ClassifyingSolvingHornClausesVerification.pdf) · [Earlier midpoint construction](./layered-cut-equivalence.md)

## Dependence on the separator bound

- For $\operatorname{Sep}(s)\le C s^\gamma$, $\gamma>1$, the recurrence gives $T_{j+1}\le C'T_j^\gamma$ and hence $\log T_h\le\gamma^h\log u+(\gamma^h-1)\log C'/(\gamma-1)$. The total is $u^{O_{C,\gamma}(L^{\log_2\gamma})}$ up to a factor $O(L)$. It is polynomial for fixed $L$ and quasipolynomial for polylogarithmic $L$. For $L=u^{o(1)}$ it is $\exp(u^{o(1)})$.
- For $\operatorname{Sep}(s)\le Cs$, we have $T_h\le (C')^h u$. The total is polynomial in $u$ and $L$.
- For $\operatorname{Sep}(s)\le Cs(\log(2+s))^a$ with fixed $a>0$, put $x_j=\log T_j$. Then $x_{j+1}\le x_j+O_{C,a}(1+\log x_j)$. Since $h=O(\log u)$, induction first bounds all $x_j$ by $O((\log u)^2)$, and substitution gives $x_h\le\log u+O_{C,a}(h\log\log u)$. Thus the total is at most $uL^{O_{C,a}(\log\log u)}$ up to a constant factor for $L\ge2$. This is quasipolynomial for all explicit $L$, and polynomial if $\log L=O(\log u/\log\log u)$.

These estimates use linear overhead in the stated gate-and-arity measure for constructing each verifier pair. Translating verifier circuits to formulas with separate Tseitin witnesses costs at most polynomial bit length. This preserves universal polynomial bounds. A quantitative linear bound in formula text length does not by itself give a linear bound in this circuit measure.

For comparison, $\mathrm{NP}\subseteq\mathrm{P/poly}$ gives polynomial-size coherent cuts for all explicitly described lengths in one step. Use the single NP language of tuples $(G,i,x)$ for which $x$ is reachable from a start at layer $i$ in the circuit-described graph $G$. Its witness is the prefix path and works even for unsafe $G$. For a fixed safe $G$, hardwire its description in a small circuit for this language. Exact reachability is a coherent cut. This gives $\mathrm{NP}\not\subseteq\mathrm{P/poly}$ from a superpolynomial lower bound on coherent cuts for any family with polynomially bounded graph descriptions. The bisection bound additionally gives a failure of the weaker finite separator hypothesis from a superpolynomial cut lower bound at fixed depth or an $\exp(u^{\Omega(1)})$ cut lower bound at subpolynomial depth.

## The fixed-depth converse and uniformity

Given any disjoint pair $P(z)=\exists p\,V(z,p)$ and $Q(z)=\exists q\,W(z,q)$, use three layers. The first edge from $(z,p)$ to the padded state $\bar z$ tests $V$ and copies $z$. The second from $\bar z$ to $(z,q)$ tests $W$ and copies $z$. All first-layer states are starts, all last-layer states are forbidden finishes, and all state widths can be equalized with padding. An edge check uses one verifier circuit and a linear number of copying and padding tests. A full path would certify $z\in P\cap Q$, so the graph is safe. Restricting the cut at the padded middle states gives a separator using at most one new constant gate. Padding with identity layers extends the reduction to any prescribed constant $L\ge2$. Thus the equivalence at fixed depth is quantitative up to the bisection bound and linear overhead in this reverse reduction.

The finite hypothesis $\operatorname{Sep}(s)=s^{O(1)}$ is Mundici's H1, allowing polynomial changes of encoding. For one direction, turn the two verifiers into separate circuit-evaluation formulas using private auxiliary variables. Disjointness gives a tautological implication and a Craig interpolant gives the separator. For the other direction, treat the formulas as the two verifiers and the common variables as the data.

Equivalently, every disjoint pair of languages in $\mathrm{NP/poly}$ has a $\mathrm{P/poly}$ separator. The finite bound immediately applies to their nondeterministic verifier circuits at each length. Conversely for each integer $s$, select a hardest finite verifier pair of size at most $s$ and pad its common data to $s$ bits. These choices need only polynomial advice in $s$, using the two verifier descriptions. Ignoring padding preserves disjointness, and restricting it recovers the original separator problem. A single polynomial bound for this one advice-defined language pair bounds $\operatorname{Sep}(s)$ at all $s$. The same worst-pair padding shows equivalence to polynomial coherent cuts for every nonuniform fixed-depth family whose graph size is polynomial in its index. [Schöning and Torán, *A note on the size of Craig interpolants*, §1](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06451/DagSemProc.06451.3/DagSemProc.06451.3.pdf)

H2 says that all pairs of **uniform NP languages** with disjoint supports have $\mathrm{P/poly}$ separators. For a polynomial-time generated family $G_n$ of safe graphs, a single uniform pair on tuples $(1^n,i,x)$ checks prefix and suffix reachability and has disjoint supports. H2 therefore supplies polynomial-size independent separator labels for all original layers and supplies coherent cuts at depth two, where there is only one interior layer. The bisection proof at higher depth installs a possibly nonuniform separator as a child boundary, so the child verifiers use advice. The H2 premise does not cover that step. If every disjoint pair of uniform NP languages instead has a separator **in P**, finitely many splits on a uniform constant-depth family give a polynomial-time evaluable cut. Each split then has uniform NP verifiers using previously obtained polynomial-time boundary predicates. This argument for growing depth would require controlling a growing set of separator algorithms and their costs. [Schöning and Torán, Theorem 2.4](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06451/DagSemProc.06451.3/DagSemProc.06451.3.pdf)

Putting a boundary circuit description in the common input does not restore H2's disjointness. An invalid midpoint separator can reject a reachable midpoint state, giving the left child overlapping prefix and suffix supports. Checking that an arbitrary midpoint circuit is valid is coNP-complete even for very simple parent graphs known safe. Membership in coNP uses a path to an erroneous midpoint value as the certificate of failure. For hardness, take an empty forbidden finish set and a prefix whose only reachable midpoint is a fixed word $z_0$ exactly when a supplied formula $F$ has a satisfying assignment. One edge can check $F$ on its source state and require target $z_0$. The boundary $S\equiv0$ is valid exactly when $F$ is unsatisfiable. A uniformly checkable positive certificate for validity of every such boundary would therefore imply $\mathrm{NP}=\mathrm{coNP}$. This obstacle concerns using arbitrary circuit codes as parameters for the recursive-pair construction.

### Four transitions with constant local separators

For the same verifier pair, every state has a public field and two witness fields. On transitions 0 and 2, check the positive verifier on the next state's public field using the current state's positive witness. On transitions 1 and 3, check the negative verifier on the current state's public field using the next state's negative witness. Passing both checks on one public word is impossible. Thus no reachable vertex is in layers 2 or later, and no vertex that can reach a finish is in layers 2 or earlier. The constant label $1[i<2]$ separates these two endpoint sets on each original layer.

A coherent cut takes 1 on positive inputs at layer 1 and 0 on negative inputs at layer 3. For every negative $x$ and positive $y$, it also satisfies $c_1(\bar x)\le c_3(\bar y)$. The two witnesses fit in the same layer-2 state to give the two required edges. If $c_1$ rejects every negative input, its restriction is a separator. Otherwise $c_3$ must accept every positive input, and its restriction is a separator. Conversely, a separator $s$ gives the labels $1,s,0,s,0$. Lean verifies both gate transfers. For a layer budget $g$ the separator budget is $g+1$, and each edge is just an input selection into one verifier circuit. The fixed-depth equivalence therefore persists even when the independent endpoint tests on every layer have constant-size separators. [Four-edge transfer](./FourEdgeVerifierCut.lean)

## What a single separator can enforce

Let a finite disjoint pair $P,Q$ lie in a key space, and suppose proposed labels read a single separator as $c_i(x)=s(\pi_i(x))$. This readout is coherent for **every** separator of $P,Q$ if and only if all start keys belong to $P$, all forbidden finish keys belong to $Q$, and every edge $v\to w$ satisfies

$$
 \pi(v)\in Q\quad\lor\quad \pi(w)\in P\quad\lor\quad \pi(v)=\pi(w).
$$

The three alternatives respectively force rejection at the tail, acceptance at the head, or equality. If they all fail, choose value 1 at the tail key and 0 at the distinct head key, consistently with $P,Q$. The endpoint conditions are necessary by the same freedom. For polynomial-size separable pairs this obstruction already works within polynomial-size separators. Modify any existing separator on the one or two unforced keys using equality tests. Edges between two neutral keys must therefore preserve a key. With the original tagged prefix/suffix pair, a neutral edge connecting different layer tags admits a separator that violates coherence. For instance, at depth three take $A=B=\{0\}$, $E_0=E_2=\varnothing$, and $E_1=\{(0,0)\}$ on one-bit states. Both interior vertices of that edge are neutral and may be labeled 1 and 0 by an independent separator.

The condition gives a useful one-pair construction at arbitrary depth. Suppose efficient maps $\pi_i$ preserve a common key along every edge and the images of the start and forbidden finish sets under their endpoint maps are disjoint. These images are existentially verified by the endpoint circuits and key maps. One separator of these images yields a coherent cut by direct composition, even if there is arbitrary branching within a key. An ordinary safe graph need not satisfy the key-image premise for a key chosen by ignoring layer tags or connecting all ends of edges.

A further distinction is between one graph-dependent finite pair and a **fixed uniform disjoint NP pair** used for all graph families via a polynomial-time direct readout. For the latter, require correctness for every separator. Applying the depth-two embedding to any uniform disjoint NP pair shows that every positive datum must map into the fixed positive language, and every negative datum into the fixed negative language. Otherwise a separator could assign the wrong midpoint bit. Such a universal fixed pair would consequently be polynomial many-one complete for DisjNP. This implication concerns direct readout to a fixed pair. The bisection proof leaves a separate question about polynomial-cost reductions to graph-dependent pairs or other forms of readout. [Dose and Glaßer, *NP-Completeness, Proof Systems, and Disjoint NP-Pairs*, STACS 2020](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2020.9)

## Depth-two verifier pairs as linear-CNF calibrated targets

The depth-two converse also gives a size-sensitive transfer to the calibrated triple problem. Start with disjoint verifier circuits on $n$ data bits of total size $g$ measured by gates and input pins. Replace each verifier by a width-three CNF using one private witness bit per gate and the usual local clauses for its evaluation. This preserves its existential support and uses $O(g)$ clauses and variables. In the depth-two graph include the auxiliary assignment in the corresponding endpoint state. Use the least even common state width $m\ge2$ that fits both endpoint formats and the padded middle state $\bar z$. Both edge predicates are then width-three CNFs with $O(g)$ clauses, including the coordinate copying and padding constraints.

Use the ordered even-rail target for this graph, now with three banks of $2m$ raw bits. Take the least critical odd arity $N=6(2^t-1)-1\ge6m$, so $N=O(g)$. The even target checks the ordered rail shapes by grouping consecutive pairs into two-pair chunks, requiring each chunk's two rail pairs to have the same status. The activation and retirement indicators of a chunk are the OR and AND of its first pair. As the scheduled indicators form a prefix, every completed event adds two bits. After activating the right bank of an edge and before retiring the preceding bank, both are one-hot and the edge CNF applies. A checkpoint guard on an edge clause $C$ has the form $\neg(a\lor b)\lor(c\land d)\lor C$. It becomes four clauses $C\lor\neg x\lor y$ for $x\in\{a,b\}$ and $y\in\{c,d\}$, giving width at most five. Consecutive event implications and padding have width at most four. The final unpaired padding bit is forced zero. Thus the target is a width-five CNF of $O(g)$ clauses on $O(g)$ raw bits. It is 1 at zero and vanishes at every odd weight, so odd vertices bridge the chosen even shapes by two unit steps. Safety excludes a full alternating chain and makes this critical target admissible. [Even-rail construction and cut restriction](./even-rail-depth-separation.md)

Let the three samples have total ordinary gate count $G$ and at most $t$ NOTs each, with at most one error per input and exact agreement at zero. The transcript argument gives a coherent cube cut

$$
 c(X)=1\!\left[|X|+1\le 2\max\!\left(\sum_{j=1}^3\rho_j(X)-1,0\right)+f(X)\right],
$$

where $\rho_j$ is the binary integer of actual NOT-input taps in topological order for sample $j$. The midpoint $\widehat z=Y_1(\bar z)$ is an accepted even vertex of positive fixed weight $w=3m$. The extracted separator at this layer is exactly

$$
 \operatorname{sep}(z)=1\!\left[\sum_{j=1}^3 \rho_j(\widehat z)\ge w/2+1\right].
$$

To implement it, substitute constants or signed data literals for every raw input, sharing the $n$ data complements and the constants across all samples. Copy each sample gate DAG once and expose its tap wires. Two ripple additions of $t$-bit integers and comparison with the fixed threshold cost $O(t)$ gates. The sum uses at most $t+2$ bits. Thus the separator costs at most $G+n+O(\log N)$ ordinary gates, with no depth assumption. The midpoint's fixed acceptance and weight give constant inputs to this readout for the source label and weight. In particular a separator lower bound $s_*$ gives $G\ge s_*-n-O(\log N)$. A separator also supplies the middle cut for the depth-two graph, which can be lifted and compiled to a calibrated triple with polynomial overhead. The two directions give the equivalence with H1 for this subclass. [Calibrated cut transfer](./parity-path-interpolation.md) · [Width-one compilation and rounding](./CriticalScoreCompiler.lean)

The depth-six PRG example already gives a linear overhead readout on a chosen layer to an ordinary distinguisher, even though independent original-layer separators are constants. The depth-two result here transfers the ordinary separator complexity of an arbitrary disjoint pair to a linear-size width-five source. The conditional PRG construction and the fixed-depth parity lower bound use different hypotheses from this exact finite size transfer. [Depth-six PRG case](./prg-layered-cut.md)


## Verified statements

The interval verifier wires its public input at the split and has budget $g+L(e+2)+2$. Lean proves the balanced cut recurrence, its explicit linear-bound specialization, and its calibrated even-rail consequence. It also checks the converse from depth-two circuit bounds, the two-edge calibrated transfer, the four-edge transfer with constant local separators, the exact transcript threshold at the middle probe, and the single-separator readout criterion. The asymptotic consequences for H1 and H2, the width-five Tseitin construction, and the sharper transcript size calculation are the mathematical arguments above. [Balanced cut](./BalancedLayeredCut.lean) · [Calibrated upper bound](./BalancedCalibratedTriple.lean) · [Two-edge converse](./VerifierCutComplexity.lean) · [Calibrated two-edge transfer](./TwoEdgeCalibratedSeparation.lean) · [Single readout](./LayeredSeparatorReadout.lean) · [Transcript threshold](./TwoEdgeTapSeparator.lean)
