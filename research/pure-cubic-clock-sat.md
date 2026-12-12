# SAT is hard with a single pure cubic feedback coordinate

For explicitly described nondecreasing physical decoders on the fixed 128-state numerical chain, exact binary-horizon endpoint evaluation is NP-hard even when every cubic monomial uses **clock bits only** and occurs in the fresh lowest output bit. The remaining output coordinates are jointly quadratic in clock and state, including their mixed terms. The fresh bit is completely independent of the state. A reflected pass gives a safe graph with an NP-hard label forced by every coherent cut. The start, probe state, and taboo are fixed integers.

The [eight-state cubic SAT construction](cubic-ordered-sat.md) uses mixed cubic monomials such as \(\alpha GU\) and \(\alpha UV\). Here the extra resource over the [jointly quadratic endpoint theorem](fixed-width-quadratic-trajectories.md) is one scalar of pure clock degree three, in the canonical independent-overwrite form with zero state taps.

## Physical letter and the clock

Write the raw state as a control bit \(c\) followed by six queue bits \(y_0,\ldots,y_5\), in high-to-low order. For a sign \(e\) and a scalar \(j\), put \(A=1+y_0+e\) over \(\mathbb F_2\). The letter is
\[
 c'=Ac+(1+A)(1+e),\qquad
 y_i'=A y_{i+1}+(1+A)c\quad(0\le i<5),\qquad
 y_5'=j .
\]
At fixed \(e,j\) it is ordered on all 128 states. For \(e=0\), the output upper values on the four successive control/head blocks range increasingly through \(0,\ldots,31\), equal \(32\), range increasingly through \(32,\ldots,63\), and equal \(63\), respectively. The low bit appended to these values is the same. The other sign follows by complementing all state bits and the scalar.

Given a SAT instance, take candidate bits \(a\) for the witness and a proposed verifier trace. Use polynomially many quadratic equations \(P_i(a)=0\) for the gate conditions and acceptance, with the instance hardwired. There exists a valid candidate exactly when the instance is satisfiable. Put
\[
 Q(a,r)=\sum_{i=1}^h(r_i+r_0)P_i(a)
\]
on the challenge field \(r=(r_0,\ldots,r_h)\). The first and last challenge give zero. Over the full challenge cube all values vanish exactly for a valid candidate: set \(r_0=0\) and use unit challenges to check every gate equation.

In decreasing significance the one-pass clock fields are
\[
 (a,\alpha,\beta,r,u_4,u_3,u_2,u_1,u_0).
\]
Each challenge therefore uses a full 32-letter packet indexed by \(u\), with common colour \(q=Q(a,r)\). Use sign and scalar
\[
 e=u_2+u_3,\qquad
 j=Q(a,r)+u_1+\beta(u_1+u_3)+\alpha(u_0+u_2).
\]
The four modes \(00,01,10,11\) have local offsets \(u_1,u_3,u_0+u_1+u_2,u_0+u_2+u_3\), respectively. The mode selector contributes only pure quadratic clock terms. The degree-three part comes entirely from \(Q\). The affine sign keeps the upper physical polynomials jointly quadratic.

## Exact packet transitions

Write \(P_q,S_q,L_q,F_q\) for the preparation, scan, latch and finish packet maps of colour \(q\). An ordered pair \((x_0,x_1)\) is stable for a packet mode if both inputs map to \(x_q\) under its colour-\(q\) packet. The complete set of required transitions is below. The rows can be obtained by the raw recurrence
\[
x\ \longmapsto\ 2\begin{cases}
32\lfloor x/64\rfloor+(x\bmod32), & \lfloor x/32\rfloor\bmod2=e,\\
32(1-e)+31\lfloor x/64\rfloor, & \text{otherwise}
\end{cases}
+j
\]
for the 32 listed low addresses in order.

| Mode | Initial states | Output colour 0 | Output colour 1 |
| --- | --- | ---: | ---: |
| Preparation | \(69,122,67,76\) | 67 | 76 |
| Preparation | \(5,58,19,64\) | 19 | 64 |
| Scan | 67 | 67 | 126 |
| Scan | \(79,126\) | 79 | 126 |
| Scan | \(19,31,64\) | 31 | 64 |
| Latch | \(79,73,70\) | 73 | 70 |
| Latch | 67 | 9 | not needed |
| Latch | \(31,9,22\) | 9 | 22 |
| Finish | \(73,69,74\) | 69 | 74 |
| Finish | \(9,5,26\) | 5 | 26 |

Only the entry to each mode must use colour zero. The two states in each stable pair cover arbitrary subsequent colours in that mode. Thus the proof does not assume a restriction on the order of nonzero challenges.

## Full interval and the safe reflected probe

Start at state \(69\), representing that no acceptable candidate has been seen. State \(5\) represents success already found. For a fixed \(a\), preparation over the full challenge cube sends \(69\) to \(67\) and \(5\) to \(19\). The last challenge has colour zero. In the scan, from \(67\) each zero leaves \(67\), the first one takes it to \(126\), and later packets operate on the stable rejection pair \((79,126)\). The last challenge therefore leaves \(67\) precisely for a valid candidate and \(79\) otherwise. From \(19\) the scan follows the stable prior-success pair \((31,64)\), ending at \(31\). The latch begins with colour zero, therefore sends \(67,31\) to \(9\) and \(79\) to \(73\). Its subsequent colours preserve their respective pairs. The finish similarly takes \(9\) to the success state \(5\) and \(73\) to \(69\). The full interval examines every candidate and ends at \(5\) precisely when the formula is satisfiable.

Let \(F\) be the one-pass product and \(I(x)=127-x\). Preparation makes \(F(122)=F(69)\) and \(F(58)=F(5)=5\). For the safe graph, add a leading pass bit \(s\), and add \(s\) to both \(e\) and \(j\). In the second pass this conjugates every letter by \(I\), giving product \(I F I\). Both degree promises are unchanged. Take start \(69\), probe state \(5\) at the first layer of the second pass, and terminal taboo \(\{58\}\).

- If the formula is satisfiable, the first pass reaches the probe. The second pass takes it to \(I(F(122))=122\).
- If it is unsatisfiable, the first pass reaches \(69\). The second takes this actual state to \(I(F(58))=122\). The hypothetical probe instead reaches \(I(F(122))=58\), the taboo.

Both instances are safe. Forward closure forces the probe to be accepted in the first case and rejected in the second. All clock coordinates and the explicit polynomial coefficient lists have polynomial length in the SAT input. The endpoint query uses the full fixed binary clock, with no data-dependent cutoff.

## Lexicographic readout on the same restricted decoder

Encode a stored answer bit by the two raw code sets \(A_0=\{69,122\}\) and \(A_1=\{5,58\}\). The answer is the complement of the physical control bit on these states. One unreflected candidate block updates the stored bit to one if the candidate is valid and otherwise preserves it. This follows from the four preparation input rows and the same scan. Since reflection exchanges \(A_0\) and \(A_1\), a reflected candidate block updates the bit to zero if valid and otherwise preserves it. For a designated candidate bit \(B\), take the orientation \(s=1+B\) instead of a separate pass bit. This is affine in the clock; the same degree restrictions hold. The endpoint now encodes the designated bit of the lexicographically last valid candidate, with default zero.

For an input to a deterministic polynomial-time machine with an NP oracle, let the most significant candidate field be a guessed transcript of its successive oracle replies. Place the accepting bit and all witness and gate bits below that transcript. Its verifier simulates the machine with the guessed replies, checks a certificate for each guessed yes reply, and requires the accepting bit to equal the simulated decision. Pad unused reply slots with zeros. The lexicographically greatest feasible transcript is the actual transcript. Given a correct prefix, a guessed yes is feasible exactly when that oracle query has a valid certificate: for a feasible yes choose its certificate and guess no on all remaining queries. For a no query no feasible yes certificate exists. Induction proves the claim. Thus the endpoint control bit is \(\Delta_2^{\mathsf P}\)-hard. On this described family, NP prefix queries also find the last valid candidate and hence the stored bit, giving completeness. This extension is for the endpoint; the safe forced-probe statement above is the SAT reduction.

## The order promise is still recognized in polynomial time

For the broader class with only pure clock cubic monomials, take an adjacent raw input pair and split the state increment by its carry. For each possible highest output row where the two values differ, their bitwise differences must vanish above it and equal one there. In each difference all pure clock cubics cancel. The other terms have joint degree at most two and the adjacent inputs differ by a fixed XOR mask on the carry case, so each difference is affine in the remaining state and clock variables. Require the left output bit at the selected row to equal one. This is one cubic equation on that affine fibre. After affine elimination it is feasible exactly when its Boolean satisfaction indicator is not the zero polynomial. Its multilinear coefficients, or its values on supports of size at most three, give a polynomial check. Apply the test to all rows and carries, using an aligned clock cover for a clipped horizon. Thus it is the trajectory problem that becomes hard under this degree restriction.

[Lean](PureCubicPacket.lean) checks the mode selector, the packet rows, monotonicity of every physical letter on adjacent inputs, and the reflection identity. It also proves the candidate update for any list of intervening challenge colours, the accumulation law for any list of candidates and the actual and hypothetical probe endpoints of the reflected scan. The [axiom audit](pure-cubic-packet-audit.log) reports propext only. The realization of candidate/challenge lists by the binary clock and the complexity reductions remain textual.

The [packet search source](search-pure-cubic-packets.cpp) records the finite search used to find the preparation, scan and latch packets. It stops at the first match in its search order. The fourth packet and the proof use the explicit parameters above.
