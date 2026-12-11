# A 16-state quartic SAT probe over F₃

There is a polynomial-time reduction from 3-SAT to a safe deterministic ordered word on the full chain of sixteen binary states. Its raw layer address is binary. The decoder is jointly quartic over \(\mathbb F_3\), Boolean and numerically nondecreasing at every raw address. A prescribed layer and fixed local state have label one in every coherent cut exactly when the formula is satisfiable. The complete product image is \(\{13\}\) for a satisfiable formula and \(\{1,9\}\) for an unsatisfiable one. In particular, rank one versus rank two is NP-hard even on sixteen states, and is equivalent to satisfiability in this family.

For each \(\mathsf{NP}\) language there is also one uniform graph per input length \(n\) on \(16\cdot2^n\) states. The query copies the input into an invariant highest state field and uses the same layer and four fixed low bits for every input of that length. This shared version gives an exact rank count across input prefixes.

## Boolean certificates by affine equations

For each clause with literal values \(l_1,l_2,l_3\), introduce Boolean selectors \(u_1,u_2,u_3\) and slack bits \(v_1,v_2,v_3\). Require over \(\mathbb F_3\)
\[
u_1+u_2+u_3=1,\qquad u_i+v_i=l_i\quad(1\le i\le3).
\]
Among the possible integer sums \(0,1,2,3\), only 1 is congruent to 1 modulo 3. The slack equation holds for some Boolean \(v_i\) precisely when \(u_i\le l_i\), since \(u_i+v_i\) is in \(\{0,1,2\}\). Thus the equations can hold exactly when the clause has a true literal. Negated literals are affine complements. Let \(z\) contain the guessed assignment and all clause selectors and slacks, and write the resulting affine residuals as \(L_i(z)\), \(1\le i\le m\). Their simultaneous zero set projects exactly to satisfying assignments. The selector and slack identities are checked in [CubicOrderRecognition.lean](CubicOrderRecognition.lean).

For fixed \(z\), enumerate the full binary challenge cube \(r=(r_0,\ldots,r_m)\) and put
\[
R(z,r)=\sum_{i=1}^{m}(r_i-r_0)L_i(z),\qquad B(z,r)=1-R(z,r)^2.
\]
The challenge bit \(B\) is Boolean on every raw address, since every square in \(\mathbb F_3\) is zero or one. The all-zero and all-one challenges both give \(B=1\). If some \(L_i(z)\ne0\), the challenge with \(r_i=1\) and all other bits zero has \(B=0\). Conversely simultaneous vanishing gives \(B=1\) at all challenges. Thus \(z\) is valid precisely when its whole challenge word consists of ones. There are at least two challenge slots, including when the equation list is empty. The explicit coefficient list for \(B\) is polynomial-size by squaring a polynomial-size quadratic list.

## Clock and raw transitions

In decreasing significance the clock fields are \((q,d,z,\alpha,\beta,r)\). Let \(M=2^{|z|+m+3}\). Use the first \(3M\) transitions, namely the three successive outer quarters \((q,d)=(0,0),(0,1),(1,0)\). The unused bit \(q\) makes the two identical scan quarters appear on either side of the bridge even though only \(d\) enters the formulas. In every quarter, each candidate \(z\) occupies the four phases \(\alpha\beta=00,01,10,11\), with the same challenge enumeration in each phase. The binary description length of the horizon and all addresses is \(O(|z|+m)\).

The four raw state bits are \((H,G,U,V)\) from highest to lowest. For Boolean inputs, write \(x\lor y=x+y-xy\), and use \(A_0(U,V)=U\lor V\) and \(A_1(U,V)=UV\). The transition is
\[
\begin{aligned}
H' &= H+\alpha d\,G(1-H),\\
G' &= (1-\alpha)G+\alpha(1-d)(G+U-GU),\\
U' &= (1-\alpha)\big((1-\beta)(U+V-UV)+\beta UV\big),\\
V' &= B(z,r).
\end{aligned}
\]
The degree is at most four in all state and clock bits together. After fixing \(q=0\), the remaining time cube is wholly legal and the square-free coefficient of \(\alpha d G H\) in the first coordinate is nonzero. Uniqueness of its multilinear representation shows that joint degree four is necessary even on legal addresses. At \(\alpha=0\) the top two coordinates are preserved and \(U'\) is OR or AND of the adjacent lower pair. At \(\alpha=1,d=0\) the top bit is preserved, \(G'\) is OR of the adjacent pair \((G,U)\), and \(U'=0\). At \(\alpha=1,d=1\) the top bit is OR of \((H,G)\), and \(G'=U'=0\). The scratch output is constant for the letter. Every displayed operation is nondecreasing on the numerical chain of its adjacent pair, so each whole map is ordered. All outputs are Boolean. The same checks apply to the unused fourth quarter.

## Exact scan and bridge maps

At phase 00 the first step writes the initial neutral challenge to \(V\). The second step therefore sets \(U=1\) by OR, and the rest of the phase keeps it one. Its endpoint scratch is the last neutral challenge, also one. At phase 01, AND reads the preceding scratch bit at each transition. It consumes the neutral bit from phase 00 followed by all the new challenge bits except the last. The omitted last bit is one. The endpoint \(U\) is therefore exactly the validity bit of the candidate, with \(V=1\), irrespective of the raw candidate-start values of \(U,V\).

In a scan quarter \(d=0\), the first step of phase 10 sets \(G\) to \(G\lor U\) and clears \(U\). All later steps in phase 10 and phase 11 preserve that new \(G\). There is no change to \(H\). The last scratch output is one, so one whole candidate sends
\[
(H,G,U,V)\longmapsto(H,G\lor\mathrm{valid}(z),0,1).
\]
All possible assignments to \(z\) occur. If \(A\) is the satisfiability bit, one full scan quarter therefore sends every raw start to \((H,G\lor A,0,1)\).

In the bridge quarter \(d=1\), the first step of phase 10 sets \(H\) to \(H\lor G\) and clears \(G,U\). All later steps that read \(G\) see zero. The final scratch is again one. A whole bridge quarter sends every raw start to \((H\lor G,0,0,1)\). This uses the existence of at least one candidate, which holds even for an empty candidate bit field.

The three quarters in succession therefore send any raw state to
\[
(H\lor G\lor A,A,0,1).
\]
If \(A=1\), this is the singleton \(\{13\}\). If \(A=0\), the two attainable states are exactly \(\{1,9\}\), witnessed by raw starts with \((H,G)=(0,0)\) and \((1,0)\). This counts the full raw product image, including starts that are not allowed in the safety instance.

## Why the same probe is forced in both outcomes

Allow the sole start \(0000\), and forbid at the terminal layer exactly the states with \(H=1,G=0\). Query state \(0101\) at layer \(M\), immediately before the bridge. The actual trajectory is at \((0,A,0,1)\) at layer \(M\) and ends at \((A,A,0,1)\), so it is safe in either case.

If \(A=1\), the allowed start reaches the actual queried state, forcing its label by forward closure. If \(A=0\), starting from the probe sends the bridge to \(1001\), and the last scan keeps \(G=0\); the probe's suffix ends at that forbidden state. Closure and terminal exclusion force label zero. The input verifier or formula determines the graph, while the layer formula \(M\) and local probe state do not contain its answer or a witness.

## One graph for each input length

Use a polynomial-size Boolean circuit for a verifier on an external input \(X\) and witness \(w\), and place \(X\) as invariant high state bits. Include the witness, all gate-output bits and all clause auxiliaries in \(z\). For example, an AND gate relation \(g=a\wedge b\) is the conjunction of \((\neg a\lor\neg b\lor g)\), \((a\lor\neg g)\) and \((b\lor\neg g)\). NOT and requiring the final output one also give clauses of length at most three. Pad shorter clauses by repeating literals. The selector equations then have affine residuals in the raw parameter bits \(X\) and the guessed bits \(z\) jointly. Multiplying by challenge bits and squaring still costs joint degree four. Within each fixed \(X\) all local order and safety calculations apply, and distinct \(X\) prefixes remain ordered.

Allow one start \((X,0000)\) in each prefix and use the same terminal taboo predicate there. The fixed probe layer and the state address \((X,0101)\) are produced by constants and wires. Writing \(A(X)\) for the verifier language, the full raw rank of the common word is
\[
2^{n+1}-\big|\{X\in\{0,1\}^n:A(X)=1\}\big|.
\]
The input is an invariant part of the raw state in this common graph, so its physical width is exponential in the external input length. For a given fixed input or formula the local construction has sixteen states.

A uniform polynomial-time evaluator for coherent cut labels on the sixteen-state family would give \(\mathsf P=\mathsf{NP}\). A polynomial-size coherent cut bound in the explicit description length for all the shared graphs would give \(\mathsf{NP}\subseteq\mathsf{P/poly}\), since the cut for one fixed graph at each length answers every input through its copied state prefix.

Lean checks Boolean agreement with the quartic transition, numerical order, the exact folds through the three relevant phases, the candidate and quarter summaries, the full raw product image and both forced outcomes. The certificate encoding across shared prefixes, address layout, and complexity reduction are proved in text. [Lean](TernaryQuarticForcedSat.lean) · [Axiom audit](ternary-quartic-forced-sat-audit.log)
