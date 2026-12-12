# Joint degree five for ordered succinct words

A polynomial-time compiler simulates every ordered succinct word of width \(m\) on the full numerical binary chain of width \(m^{O(1)}\), at joint Boolean degree at most five. It preserves old trajectories at block boundaries, safety, both forcing witnesses, and exact full product rank. Thus PSPACE-complete forced probes and endpoint decisions are possible at exact rank one, and testing rank at most any fixed \(r\ge1\) is PSPACE-complete. The shared reduction still uses one graph per input length, with the query bits directly occupying clock coordinates at the probe.

The drop in degree comes from matching the highest-degree terms across ordered validation and arithmetic modes. Validation pads fix unshifted intended states. The arithmetic schedule never executes these pads.

## State, clock and validation

Use the [ordered factorization, trace challenge, carry cells and pads](./joint-degree-six-pspace.md) of the degree-six compiler. Each old letter is a padded sequence of adjacent logical moves. A trace checker accepts just the correct direction and target, rejecting outward boundary moves. The challenge polynomial \(Q\) has clock degree at most three and tests the gate and acceptance equations. The polynomial \(S_w\) has joint degree at most two and tests work-state equality to the reported target, including unused high bits. The xor with a common challenge reference bit makes both tests zero at the first and last challenges. Every individual failed equation is detected by some unit challenge.

Write the physical state \(x=4w+2b+s\), with work state \(w\), marker \(b\) and scratch \(s\). In direction \(\beta\), marker \(1-\beta\) admits the move, and marker \(\beta\) suppresses it. Use canonical old-boundary code \(4w+3\). The clock fields in decreasing significance are
\[
(\text{old address},\text{factor},a,\beta,u,r,s_1,s_0,\text{rep},\ell).
\]
Here \(a\) is the proposed trace, \(u\) selects validation or arithmetic, \(r\) is the challenge, \(\ell\) selects the last slot and the repetition field has exactly \(p\) values, with \(p\) a power of two. Choose \(p=O(\log(m+2))\) large enough that every logical code is below \(2^{p-1}\) and every level \(2w+b\) has two spare high bits in its \(p\)-bit word. Use at least \(2p+2\) physical bits to retain the original shift bounds.

For each challenge in validation use this schedule:

| Stage | Slot zero | Slot one |
|---|---|---|
| 00 | Guard | Guard |
| 01 | Guard | Guard |
| 10 | \(M_\beta\) | \(B\) |
| 11 | \(N_\beta\) | \(B\) |

Write \(e=1+\beta+Q\). The guard keeps \(w\) and writes \(b'=bs+\beta(b+s)\) and \(s'=e+S_w\). The marker rule is AND for \(\beta=0\) and OR for \(\beta=1\). Both are ordered on the numerical two-bit input \((b,s)\). The new scratch is constant at fixed work and clock, so the full guard is ordered. The pads \(M_\beta,N_\beta\) are the existing globally ordered quadratic maps. They fix the intended validation states because the three-bit plane at \((p+1,p,p-1)\) is zero. The normalization \(B(w,b,s)=(w,b,b)\) is affine and ordered. The actual compiler needs no separate trace flag.

At entry to every challenge \(s=b\), from the preceding normalization or arithmetic. The first guard consequently retains the marker. Subsequent guards read the flag just written at the same challenge. When \(Q+S_w=1\), they reset the marker to \(\beta\), which stays unmatched. When \(Q+S_w=0\), they preserve a matched marker. Unit challenges detect every nonzero trace or work constraint separately. Thus the full scan rejects exactly when some constraint fails and exits with \(s=b\).

## Arithmetic and cancellation

In arithmetic use the same phase fields with this schedule:

| Stage | Slot zero | Slot one |
|---|---|---|
| 00 | \(L\) | \(I\) |
| 01 | \(C_\beta\) | \(R\) |
| 10 | \(P_\beta\) | \(L\) |
| 11 | \(R\) | \(I\) |

The fixed ordered primitives are the earlier left and right shifts, carry and copy, jointly quadratic in state and direction. The carry invariant adds \(s\) to \(2w+b\) when \(\beta=0\) and subtracts \(1-s\) when \(\beta=1\). There is no overflow or underflow on the intended inputs, and the copy pass returns the final scratch \(\beta\) to the bottom. Since \(s=b\) at entry, the work changes by a unit step precisely on a match, and the arithmetic exits with \(b=s=\beta\). The result is idempotent, so the same arithmetic word can run at every challenge after validation. The only accepted trace-direction block executes its prescribed elementary move. The final direction restores code \(4w+3\).

Let \(V,A\) be the validation and arithmetic maps and let \(J_2\) extract the homogeneous quadratic part in state and direction. The coefficient of the full degree-three phase monomial \(s_1s_0\ell\) is the xor of the eight slot maps. Therefore the total degree-five part of \(A\) is \(s_1s_0\ell J_2(C_\beta+P_\beta)\): the two shifts of each kind and both identities cancel. The guard has joint degree at most three and uses only the one-bit selector \(1+s_1\). The degree-five part of \(V\) is thus \(s_1s_0\ell J_2(M_\beta+N_\beta)\), since normalization occurs twice. The two expressions coincide by the Lean-checked quadratic identity for the existing pads. Consequently \(V+u(A+V)\) has degree at most five. Every letter and the degree computation hold on the full raw domain.

## Exact rank by a saturating prefix

Pad the logical chain to \(M=2^d\) states. A leading ordered padding letter projects each added state to the last original state. Extend each old letter by its last original value. Padding therefore preserves the old rank, including for an empty word. A whole aligned binary sector can repeat the padding letter, since it is idempotent. Choose \(p\) for \(M\) as above, put \(H=2p\), and use \(S=d+2+H\) physical bits. This enlarges the register without changing the arithmetic planes.

Prepend a binary clock sector indicated by a new high bit \(v\). In prefix validation replace stages 00 and 01 by the following maps in both slots, preserving the pad and normalization stages:
\[
L_e(x)=2\min(x,2^{S-1}-1)+e,\qquad
R_{\beta,e}(x)=4\lfloor x/8\rfloor+2\beta+e.
\]
Both maps are ordered. The upper rows of \(L_e\) agree with \(L\) and its scratch is a fresh constant at each clock. For \(H\) repeats of the same fill bit, induction gives
\[
L_e^H(x)=\min(2^H x+e(2^H-1),2^S-2+e).
\]
For \(H\ge1\) this value divided by \(2^H\) and rounded down equals \(\min(x,2^{S-H}-1)\), for either fill bit. Each \(R_{\beta,e}\) updates work \(w\) to \(\lfloor w/2\rfloor\), ignoring both old low bits. After \(H\) repetitions its work output on \(L_e^H(x)\) is therefore
\[
\left\lfloor\frac{\min(x,2^{S-H}-1)}4\right\rfloor.
\]
This ranges over exactly \(0,\ldots,M-1\). The two following pads fix this range's current codes, whose high plane is zero. Normalization sets \(b=s=\beta\).

In prefix arithmetic swap stage 00 from \((L,I)\) to \((I,L)\). The stage still applies exactly \(p\) left shifts, and the rest of the arithmetic is unchanged. All prefix arithmetic inputs are unmatched, so the work value is fixed. Every subsequent prefix validation cycle keeps that value since it is within the clamp range. The prefix ends with direction \(\beta=1\), has exact image \(\{4w+3:0\le w<M\}\), and fixes each of these codes.

Write \(V_0,A_0\) for the changed maps. The full degree-four part of \(V_0+V\) is \(s_1s_0J_2(L)\). Indeed \(R_{\beta,e}\) plus the ordinary guard has degree at most two, due to cancellation of the common scratch term \(Q\). Apply this as a common change on \(s_1=0\), plus the additional change \(L_e+R_{\beta,e}\) in stage 00. The additional change has degree at most two and its quadratic part is exactly that of \(L\). The arithmetic swap adds \(L+I\) to both slots of stage 00, so \(A_0+A\) has the same degree-four part. Hence the difference of the two sector decoders
\[
(V_0+V)+u\big((A_0+A)+(V_0+V)\big)
\]
has degree at most four. Multiplying this difference by the new binary sector selector leaves total degree at most five.

An [alternative retraction inside the validation loop](degree-five-inline-retraction.md) uses the same quadratic clip twice, so its contribution to the highest phase coefficient cancels. An [independent degree-five simulation](joint-degree-five-run-through.md) runs the same arithmetic during verification and execution.

## Complexity transfer

The physical bit count is \(O(\log(m+2))\). The constant-degree formulas expand to explicit algebraic normal form in polynomial time. No phase, trace or challenge field requires a table over the entire clock. Each old letter occupies the same power-of-two-length block. Old probes preserve the literal old fields and gain only fixed leading and trailing coordinates. In the shared family the query bits remain a direct projection into the same length-dependent graph.

Simulation at boundaries preserves positive paths and negative suffixes to taboo states, as well as safety. The prefix sends the full raw chain onto exactly the encoded logical chain, and on those codes the product is conjugate to the old one. Apply the [PSPACE-complete shared probes and rank-one versus rank-two source words](./ordered-two-letter-compilation.md). In the source an aligned reset to the original start gives exact rank one without affecting either forcing witness. Adding isolated fixed states gives the fixed thresholds \(r\) and \(r+1\). Endpoints and ranks have polynomial-space evaluators by scanning the clock with a stored current state and enumerating starting states as necessary.

A common polynomial bound on general indexed cut circuit size for safe exact-rank-one words of degree at most five is equivalent to \(\mathsf{PSPACE}\subseteq\mathsf{P/poly}\). A small cut for a shared graph restricts to a circuit on its literal probes. Conversely a circuit for polynomial-space suffix safety can be specialized to the graph. The uniform polynomial-time compiler equivalence is with \(\mathsf P=\mathsf{PSPACE}\).

Lean in the degree-six package checks the unchanged pads' order, invariants and quadratic signatures. [Lean retraction](./FilledOrderedRankRetraction.lean) checks the filled clamp and the normalized image and fixed codes. [Replay](./check-degree-five-assembly.py) checks the shorter arithmetic, order on a full example chain and exact degree on a representative raw state-clock cube. The clock cancellations and complexity transfer are written arguments. [Axiom audit](./filled-ordered-rank-retraction-audit.log) · [Replay log](./degree-five-assembly-replay.log)
