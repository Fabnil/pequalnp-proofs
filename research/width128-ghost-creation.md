# A width-128 physical bridge created by an ideal trajectory

There is a jointly quadratic width-128 independent-overwrite clock with three consecutive strict plateaus such that both virtual ordinal bridges are identities, but the physical bridge across the middle plateau has rank two. Here a virtual plateau replaces a zero coarse feedback slope by a nonzero even-parity slope, so that its first and last eight feedback samples stay unchanged and all trajectories finish on the three canonical tracks.

## Clock and exact outputs

Use six raw queue bits, one control bit, and zero feedback taps, including zero control tap. Encode a raw state as \(64c+\operatorname{bin}(y)\), with the head the most significant bit of the six-bit queue \(y\). At an active step shift out that head and append \(J(t)\), keeping the control. At a failed head test at sign \(B(t)\), write control \(1-B(t)\) and queue \(c,c,c,c,c,J(t)\), where \(c\) was the old control.

Write \(t=64H+8v+r\), with three bits each in \(v,r\), and at least two bits in \(H\). Use
\[
 B(t)=r_2+H_0+H_1,\qquad
 J(t)=(1+H_1)(r_1+r_2)+(1+H_0)(v_0+v_1)
\]
over \(\mathbb F_2\). The least supported sign bit has weight four, and the next has weight 64. For \(H=0,1,2\), the phases are \(0,1,1\). In phase \(e\) the signs in one period are \(e^4(1-e)^4\). In these three plateaus the residue labels are \(r_1+r_2,r_1+r_2,0\). The coarse slope is \(v_0+v_1,0,v_0+v_1\), respectively. The middle plateau alone is flagged. Its virtual replacement adds \(v_0+v_1\), which vanishes at \(v=0,7\).

The first plateau's canonical image, ordered by fixed control zero, toggling control, fixed control one, is \((0,60,124)\). The virtual middle image is \((28,76,126)\), and the right image is \((0,64,126)\). The values below are the raw midpoint and final states of the two continuations.

| Initial canonical state | Virtual middle | Virtual final | Physical middle | Physical final |
|---:|---:|---:|---:|---:|
| 0 | 28 | 0 | 28 | 0 |
| 60 | 76 | 64 | 60 | 0 |
| 124 | 126 | 126 | 124 | 64 |

Thus each virtual ordinal bridge is the identity, whereas the physical bridge sends \((0,1,2)\) to \((0,0,1)\).

## Why the first mismatch changes direction

After any failed head test in a strict plateau, the newly written five uniform head bits survive the at most four ensuing active steps. If the old control differs from the failed sign, it stays fixed. If the old control equals the failed sign, it switches at the next run boundary and then continues to toggle at run boundaries. Each trajectory coalesces with the corresponding canonical track by the next run boundary. Track endpoints can be found by running the final eight letters from raw representatives \(0\) and \(127\) for the fixed controls and \(64e+63(1-e)\) for the toggle. Any nonideal initial queue fails within six steps. In the first plateau an ideal one has a discrepancy at emission zero, since the ideal affine emission template in phase zero is \(1+r_1+r_2\). In the right plateau an ideal one fails as described below. These observations ensure that the left and right images consist exactly of the three tracks.

In phase one the ideal raw queue at an aligned boundary is \(111100\), so both 60 and 124 are ideal inputs for the middle plateau. The ideal emission is \(B(t+6)=r_1+r_2\) in phase one. Under the virtual replacement the first discrepancy is at emission slot \(8\). It reaches the head at slot \(14\), whose sign is zero. Control zero therefore enters the toggling track, and control one stays fixed. In the actual middle plateau there is no mismatch, and states 60 and 124 reproduce themselves at its end. State 0 immediately fails in phase one, locks to fixed control zero, and follows the same track in both versions.

The right plateau also starts in phase one, but now \(J=0\) at \(v=0\). The two surviving ideal queues first see a discrepancy at emission slot \(2\). It reaches the head at slot \(8\), whose sign is one. This time control zero stays fixed and control one enters the toggling track. The virtual trajectories already entered their canonical tracks. A strict plateau with the same phase continues those tracks regardless of feedback. The two possible retirement orientations differ because the raw delay is six while the strict sign period is eight.

## The periodic word has no virtual nonidentity anywhere

Continue the very same formula to all plateau indices \(H\) in a binary clock of any length. Its plateau phases repeat \(0,1,1,0\). At \(H=3\bmod4\), the residue label is zero so no control has a matching ideal template, even though its coarse slope is zero. Its actual and virtual maps agree. At this boundary the preceding three canonical inputs are \(0,64,126\) from phase one. In phase zero, the first two have all-zero initial queues. Their first failed head is slot four, of sign one, sending control zero to fixed zero and control one to the toggle. The point 126 fails its first head, of sign zero, and stays at fixed control one. Thus the virtual bridge at \(2\to3\) is identity. The \(3\to0\) boundary is same-phase and is also identity.

The complete virtual periodic sequence therefore preserves all three ordinals indefinitely. In the actual sequence the rank-two event \(001\) occurs every four plateaus, with identity ordinal maps elsewhere after folding the middle plateau into its two neighboring ordinary boundaries. Two copies of \(001\) give rank one. This excludes repairing virtual event containment by allowing a witness at any distance from the created physical event.

[Deterministic replay](check-width128-ghost.py) checks the complete tables. For pure affine residue labels and the same even-parity virtual replacement it also checks these three-plateau windows over all 64 feedback tap choices and both orientations. Among cases in which both virtual bridges are identities, it finds 24 creations of type \(001\) and 24 reflected creations of type \(122\) at a same-phase exit, with none in the tested opposite-phase exits. [Replay output](width128-ghost-replay.log) The displayed example has the joint quadratic clock above and a direct textual proof.
