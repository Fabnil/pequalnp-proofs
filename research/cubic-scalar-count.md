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

For a threshold \(t\ge1\) with \(t\le2^{|a|}\), start at the even offset \(w_0=m/2-2^{h+1}(2^{|a|}-t+1)\). The bit of weight \(m/2\) in the final \(w\) is zero iff \(S\ge t\). Choosing a majority threshold on the witness bits gives the \(\mathsf{PP}\)-hard point query. These are endpoint statements. A forced label in every coherent cut would additionally require one addressed probe forced on the accepting path and forced out by a taboo-reaching suffix in the other case.

Lean verifies the parity update, pairing, exact cancellation of the one-packet delay, and the ordered comparison across the two preliminary-step tail branches. The packet arithmetic is checked in the [companion formalization](CubicLiveTransport.lean). The degree calculation and counting reduction are established in the text. The finite replay checks full raw-chain order, joint degree, and every in-range compact packet for \(p=2,4\). [Axiom audit](cubic-scalar-count-audit.log) · [Replay](check-cubic-scalar-count.py)
