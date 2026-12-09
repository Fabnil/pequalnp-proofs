# Product rank can lose one state at a time at fixed binary degree

On a full chain of \(2^s\) states with ordinary numerical bit order, there is a sharp distinction between one nonidentity letter and its rank loss after previous letters. A single nondecreasing letter of exact bit degree at most \(d\) has defect at least \(2^{s-d}\) for \(d\ge1\). But a degree-six joint clock and state decoder over \(\mathbb F_2\), with a binary clock of \(O(s)\) bits, can have exponentially many consecutive rank-loss events costing exactly one state each. At degree seven, exact product rank is \(\#\mathsf P\)-hard even though the decoder is ordinary and all transitions are nondecreasing.

## Direct proof of the one-letter bound and its clock version

For a word on a full \(q\)-bit clock cube, pick the highest changed state bit \(k\) across all times, and subtract its identity bit from the output bit. This is a nonzero polynomial of degree at most \(d\) on the \(q+s\) clock and state bits. It is supported on at least \(2^{q+s-d}\) assignments. Indeed an inclusion-maximal nonzero monomial retains its nonzero coefficient after any assignment to variables outside it, so each such restriction has at least one nonzero evaluation.

For a fixed time and high state prefix above \(k\), the states form an invariant block of size \(2^{k+1}\). Monotonicity makes the highest local output bit a threshold at cutoff \(T\), while the identity has cutoff \(2^k\). These bits differ at exactly \(|T-2^k|\) states. The image count in the lower output half is at most \(\min(T,2^k)\), and in the upper half at most \(\min(2^{k+1}-T,2^k)\), so that block loses at least \(|T-2^k|\) ranks. The sum of the letter defects thus dominates the polynomial support. Taking \(q=0\) proves the individual-letter theorem. This proof applies over any field. [Local rank loss in Lean](BinaryThresholdCoefficient.lean)

There is a related sharp bit-dependence bound without a rank promise. Output bit \(j\) can depend only on input state bits \(i\ge j-d+1\). If toggling bit \(i\) can change output bit \(j\), its derivative has degree at most \(d-1\) and therefore at least \(2^{s-d}\) pairs disagree. As the numerical input increases, output bit \(j\) toggles at most \(2^{s-j}-1\) times, since each toggle crosses an output multiple of \(2^j\). Each such input breakpoint is crossed by at most \(2^i\) pairs with their original bit \(i\) zero and then flipped. Hence the number of disagreements is less than \(2^{s-j+i}\), proving \(j-i<d\). The example \(f(x)=\min(2^{d-1}x,2^s-1)\) attains the boundary for \(1\le d\le s\). Its saturation flag is the OR of the top \(d-1\) bits and its output bit \(j\ge d-1\) is the OR of that flag and input \(x_{j-d+1}\).

## Many single-state losses in the product

Preserve a high state field \(x\in\{0,1\}^h\) and use a four-state local chain in each high block. Put \(K=2^h\). The clock has high candidate field \(a\in\{0,1\}^h\), a two-bit phase, and a low field \(r\in\{0,1\}^h\). For each candidate in increasing order, apply the following maps in order, with one phase per all \(r\):

1. Apply \(R=(0,1,2,2)\).
2. Apply \(M=(0,1,3,3)\) if \(\sum_i r_i(x_i-a_i)\ne0\). Otherwise use identity.
3. Apply \(L=(0,1,1,3)\).
4. Use identity.

The three maps are idempotent and fix the two anchors \(0,1\). The first \(R\) leaves three image states per high block, with live state \(2\). For each candidate \(a\), the guard phase moves live state \(2\) to \(3\) exactly in the blocks with \(x\ne a\). Thus \(L\) removes the live state exactly in the block \(x=a\); elsewhere the live state \(3\) remains until the next \(R\) restores it to \(2\). Each candidate contributes one new unit rank loss. The total defect is \(2K\), and the property concerns all \(K\) separate loss events. Over \(\mathbb F_2\) the joint degree is at most six, with degree two each for the phase selector, guard and local bit differences. Over a fixed prime field the guard's nonzero indicator has degree at most \(2(p-1)\), giving joint degree at most \(2p+2\). This uses only the specified \(2h+2\) clock bits.

At state degree at most three alone one can achieve the unit losses with a smaller ratio to the per-letter lower bound. For each candidate, apply \(R\), scan the \(h\) candidate literals with \(M\) conditional on their mismatch, then apply \(L\). Opposite high-field blocks are distinguished with one literal bit per letter. For \(L_0<K/2\) distinct candidates the product defect is \(K+L_0\), under three times the one-letter lower bound \(2^{h+2-3}=K/2\), and still has \(L_0\) separate unit rank-loss events. This latter implementation only asserts the state-degree bound.

For two individual minimal-defect degree-two letters, there is already a nondivisibility example on eight states. The maps
\[
 f=(0,0,1,1,2,3,4,5),\qquad g=(0,0,1,2,4,5,5,7)
\]
have defect two each. Every output bit has zero full cubic coefficient as an integer, so its degree is at most two over all fields. Their composition has image \(\{0,1,2,4,5\}\) and defect three.

## Exact rank counts satisfying inputs

With an ordinary Boolean formula \(\varphi\) on \(h\) bits, add a trace field \(z\) to each candidate \(a\). In the mismatch phase take the error list to include the differences of high state bits from \(a\), the quadratic local gate constraints for a trace of \(\varphi(a)\), and the acceptance constraint. Apply \(M\) iff the dot product of \(r\) with that list is nonzero. All errors vanish for some trace exactly when \(x=a\) and \(\varphi(a)=1\). Scanning all challenges detects every failed candidate. It follows that the final live state is removed from exactly the satisfying high blocks, so the exact rank is \(3K-\#\operatorname{SAT}(\varphi)\). The joint decoder degree over \(\mathbb F_2\) rises to seven. Its number of time bits and its ordinary description length are polynomial in the input formula length. Exact rank evaluation is therefore \(\#\mathsf P\)-hard, and threshold comparisons for the rank include majority satisfiability.

The product examples and counting reduction are text proofs. Their absolute rank defects are exponential in the number of high state bits.
