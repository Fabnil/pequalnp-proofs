# Counting cubic clock bits with an ordered cubic word

Computing the exact indexed endpoint of a numerically ordered word of joint degree three is \(\#\mathsf P\)-hard under polynomial-time metric reductions. One prescribed endpoint bit suffices for a \(\mathsf{PP}\)-hard decision problem. The state and address bit lengths are polynomial in the source instance. The physical width is exponential. The new part is the ordered realization of the count via a dense binary clock. Exact gap computation for cubic Boolean polynomials is already known to be \(\#\mathsf P\)-hard. [Montanaro, Quantum circuits and low-degree polynomials](https://arxiv.org/abs/1607.08473)

## The packet with an arbitrary supplied bit

Let \(p\ge2\) be a power of two and put \(m=2^{p-1}\). Use the [dense ordered increment packet](cubic-live-transport.md) with a \(2p+1\)-bit working register \(X\) and one separate lowest scratch bit. A packet is \(2p\) consecutive transitions. The compact work codes are \(X=2m+w\) with \(0\le w<m\). The \(p\) left letters expand the work code so that its upper word is \(X\) and its carry is the entering scratch \(b_0\). On the first right letter, the high state bit selects a preliminary step that sets the carry to \(b_*=(X\bmod2)\lor b_0\). The subsequent carry sweep returns the code \(X+b_*\) if \(w+b_*<m\), independently of all other scratch values in the packet. Both work letters are quadratic in state. An affine phase bit selects which one to apply, and the fresh scratch is a common cubic clock row.

Starting from an even code, two consecutive packets with the same entering scratch \(q\) therefore advance by \(2q\) and return to an even code. This uses the same clock and algebraic degree in both packets. [Lean pairing and delayed input](CubicScalarCount.lean)

## Counting and threshold readout

Let \(P_1(a),\ldots,P_h(a)\) be the quadratic gate checks and final accept check of a polynomial-size Boolean verifier circuit. The candidate bits \(a\) include the input witness and its deterministic gate trace. Each accepted witness has exactly one passing trace. With \(\rho=(r_0,\ldots,r_h)\), write

\[
Q(a,\rho)=\sum_{i=1}^{h}(r_i+r_0)P_i(a).
\]

For every failing candidate this is a nonzero linear form in \(h+1\) bits and has weight \(2^h\). For a passing candidate it is identically zero. Also the final raw address of the \((a,\rho)\) fields has \(Q=0\).

Use the binary clock fields \((a,\rho,\text{copy bit},\text{local packet slot})\) in numerical order. Every letter writes scratch \(Q(a,\rho)\), ignoring the copy bit and slot. Thus each \(Q\) is fed twice, with a one-packet delay because a packet reads its entering scratch. The input scratch is zero. After that initial zero, each nonfinal \(Q\) appears twice and the final \(Q=0\) appears once. The initial and final zeros leave an even code unchanged. If \(S\) is the number of accepted witnesses, the terminal working code is

\[
X_{\rm end}=X_{\rm start}+2^{h+1}(2^{|a|}-S).
\]

Choose \(p\) to be the next power of two at least \(|a|+h+4\). The number of address bits is \(|a|+h+2+\log_2(2p)\), the state bit count is \(2p+2\), and the explicit polynomial decoder is constructible in polynomial time. The bound \(0\le w<m\) holds throughout the macro boundaries if the initial \(w\) is any even value at most \(m/2\). The final displayed count is decoded by subtraction and division by a power of two.

For a threshold \(t\ge1\) with \(t\le2^{|a|}\), start at the even offset \(w_0=m/2-2^{h+1}(2^{|a|}-t+1)\). The bit of weight \(m/2\) in the final \(w\) is zero iff \(S\ge t\). Choosing a majority threshold on the witness bits gives the \(\mathsf{PP}\)-hard point query.

## A safe graph with an exact counting boundary in every cut

Let \(T=2^{|a|+h+1}\) be the number of distinct candidate and challenge addresses and \(C\) the number with \(Q=1\). Add a leading pass bit to the clock and XOR it into the fresh scratch row. Use the same packet throughout. The first pass counts \(Q\), starts at \(X=2m\) with scratch zero, and reaches the midpoint with \(X=2m+2C\) and scratch zero. The second pass counts \(1+Q\). Its first entering bit is zero and its final supplied pair has colour one. The one-packet delay omits exactly the final one. Thus from any even compact midpoint code with zero scratch it advances by \(2(T-C)-1\). The incoming zeros leave the even code unchanged. Every earlier duplicated pair takes the even code to an even code, and the single last one advances it by one. These computations stay in range on the midpoint test domain \(X=2m+2u\) with \(0\le u\le T\), since \(m\ge4T\).

Declare a state forbidden at the terminal layer iff its work value exceeds \(2m+2T-1\). The actual trajectory ends exactly at this boundary and is safe. At the midpoint, call the raw state with work \(2m+2u\) and scratch zero the probe indexed by \(u\). The probe \(u=C\) lies on the actual trajectory, so every coherent cut includes it. For every \(u>C\), the probe's own suffix reaches a forbidden state, so every coherent cut excludes it. The maximum index included by **any** coherent cut among these probes is therefore exactly \(C\).

If a cut is downward closed within each layer, the probe indexed by \(u\) is included exactly when \(u\le C\). Hence a single prescribed probe gives a \(\mathsf{PP}\)-hard decision problem for downward-closed coherent cuts. Such a cut exists because the canonical safe suffix sets of these ordered maps are downward closed. For arbitrary coherent cuts, guessing an included probe with \(u>K\) decides whether \(C>K\). A uniform polynomial-time evaluator of one coherent cut for all safe cubic words would put this \(\mathsf{PP}\)-complete threshold problem in \(\mathsf{NP}\), and thus imply \(\mathsf{PP}=\mathsf{NP}\).

The same construction can put the external input of a fixed verifier into unchanged leading state bits, using one graph per input length, one start per lane and the same terminal predicate in every lane. If all these graphs had polynomial-size coherent-cut circuits, guessing the probe index with the circuit hardwired for each length would give \(\mathsf{PP}\subseteq\mathsf{NP/poly}\). Together with the [shared bounded-fibre SAT probes](cubic-four-fibre-forced-sat.md#uniform-and-nonuniform-cut-consequences), a polynomial-size bound for all safe cubic graphs would give \(\mathsf{PP}\subseteq\mathsf{P/poly}\), since \(\mathsf{NP}\subseteq\mathsf{P/poly}\) implies \(\mathsf{NP/poly}\subseteq\mathsf{P/poly}\). A universal uniform polynomial-time cut evaluator would give \(\mathsf P=\mathsf{PP}\) by combining the two reductions.

## Physical width and verification

For the supplied-clock counter alone, polynomial physical width gives a deterministic polynomial-time endpoint algorithm. The compact residual only increases. From an even value, locate the first later packet whose entering scratch is one. Until then all packets fix the work value. Its entering bit is the fresh polynomial at the last slot of the preceding packet. Fixing those slot bits leaves a bounded-degree polynomial on the packet index. Existence in any address subinterval reduces to nonzeroness on its aligned cubes. From an odd value the next packet always advances. At most \(m-1\) strict advances occur under the in-range promise. Thus the counting application uses exponential physical width, while a polynomial-width hard construction needs additional state-dependent control.

Lean verifies the parity update, pairing, both delayed final-bit rules, the complementary threshold comparison, and the ordered comparison across the two preliminary-step tail branches. The packet arithmetic is checked in the [companion formalization](CubicLiveTransport.lean). The degree calculation, counting reduction, and cut argument are established in the text. The finite replay checks full raw-chain order, joint degree, and every in-range compact packet for \(p=2,4\). [Axiom audit](cubic-scalar-count-audit.log) · [Replay](check-cubic-scalar-count.py)
