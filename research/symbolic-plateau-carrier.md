# One affine carrier for the complete table of a strict width-32 plateau

Consider the canonical independent-overwrite core with raw four-bit register and control \(c\). A physical active letter at sign \(B(t)\) shifts the register and keeps \(c\); the inactive letter writes new control \(1-B(t)\) and three upper queue bits equal to the old control. Its raw feedback bit is
\[
  J(t)+C c'+\lambda_1 y'_1+\lambda_2 y'_2+\lambda_3 y'_3
\]
in terms of its upper output \((c',y'_1,y'_2,y'_3)\), with fixed coefficients \(C,\lambda_i\). This is the [canonical feedback form](high-rank-feedback-fibres.md). Let an aligned plateau have length \(R=2^\ell\ge16\). Its clock address is \(RH+4v+r\), \(0\le r<4\). On this plateau the sign is \(e(H)+\operatorname{bit}_1(r)\), where the phase \(e\) is affine, and \(J\) is any joint quadratic in the binary address.

The complete raw plateau map is determined by a constant-size affine profile of \(H\), one quadratic bit of \(H\), and the membership flag of \(H\) in **one fixed affine subspace** \(U\) (possibly empty). The mixed coefficient rank of \(J\) is unrestricted. If \(H\notin U\), the plateau image has at most three points. The direction of \(U\) does not depend on the phase or control. In particular, after pairing plateaus by substituting \(H=(G,0)\) and \(H=(G,1)\), the two flags are empty sets or affine cosets of the same direction. Nonempty cosets are identical or disjoint.

## Track retirement and the eight-slot trim

The ideal queue for an all-active trajectory consists of the four intended heads \(B(t),B(t+1),B(t+2),B(t+3)\). If the supplied raw state does not match the first four heads, its first failure occurs in the first four steps at a known position, independent of feedback. If it does match, a discrepancy in the ideal feedback at time \(t\) gives the first failure at \(t+4\). The sign at that failure equals the sign at \(t\), by the strict period four.

Every failure settles into one of three tracks. If the old control differs from the current sign, it is unchanged and the newly uniform upper queue locks to the end of this run. The subsequent sign-matching singleton run has only two shifts, so the next opposite sign again encounters the wrong head and locks without changing control. These are the two fixed-control tracks. If the old control equals the current sign at the failure, it flips and writes a queue whose first three bits are the old sign. Fewer than two shifts remain in the current run. At the next run boundary it therefore fails immediately with control equal to the new sign and flips again. This is the toggling track. At or before the first step of the next run the exact dynamics within each track are independent of the failure's position, because the inactive upper reset has a unique raw decoration.

Reserve the final eight letters. If a discrepancy occurs before them, the failure occurs by slot \(R-5\). Its track is therefore established by the entrance to the final four slots, which have signs \(e,e,1-e,1-e\). The raw terminal state for each of the three tracks is determined by those four letters. A representative for fixed control \(e\) starts this final four-slot word with uniform \(e\) queue: even if its actual lowest raw bit differs, the first two shifts leave head \(e\), then the first opposite-sign reset merges the two paths. For fixed control \(1-e\), use uniform \(1-e\) queue; the wrong head guarantees immediate coalescence. For the toggle use control \(e\) and uniform \(1-e\) queue, again coalescing at the first step. The three points so obtained are distinct at the terminal boundary by their control and head pairs. If there is no discrepancy in the prefix, the true queue at the start of the final eight slots is exactly the ideal queue, and these eight letters give the output independently of all earlier data. This also explains why only the phase of the first discrepancy before the trim matters for the full table.

## Compare all four residues symbolically

Set \(V=R/4-2\), so \(0\le v<V\) is the part before the final eight slots. On every such ideal letter the discrepancy is
\[
 D_{c,r}(H,v)
 =q(H)+\gamma_{c,r}(H)+P_0(v)+(\xi(H)+\eta_r)\mathbin{\cdot}v .
\]
Here \(q\) is the pure high quadratic of \(J\), \(P_0\) is its fixed homogeneous quadratic in the \(v\) field, \(\xi,\gamma_{c,r}\) are affine, and \(\eta_r\) is fixed. Indeed the ideal feedback check subtracts the prescribed \(B(t+4)\) and substitutes the periodic head template in the other state coordinates. For each residue that introduces only an affine phase contribution and the term \(C c\). The four functions have exactly the same quadratic part on \(v\) and the same high-dependent mixed slopes. Their differences of slopes are fixed by the coupling of the two residue bits to \(v\).

First inspect the four bits \(b_{c,r}=D_{c,r}(H,0)\). If any is one, the least such residue is the first discrepancy. If all are zero, let \(d\) be the least coordinate of \(v\) at which some \(\eta_r+\eta_0\) has a one, and put \(v_*=2^d\). If all the differences vanish, use \(v_*=\infty\). For \(v<v_*\), the four discrepancies all equal
\[
 F_H(v)=P_0(v)+(\xi(H)+\eta_0)\mathbin{\cdot}v .
\]
Thus an earlier discrepancy in \(0\le v<\min(V,v_*)\) has residue zero. If there is none and \(v_*<V\), at \(v_*\) the four bits do not all agree, so some bit is one. They are determined there by the one affine sample \(F_H(v_*)\) and known offsets. Otherwise the prefix is discrepancy free.

Write \(m(H)=\xi(H)+\eta_0\). The least support point of \(F_H\) on its full cube is exactly
\[
 \min\Bigl(
    \{2^j:m_j(H)=1\}
    \ \cup\
    \{2^i+2^j : [v_iv_j]P_0=1\}
 \Bigr)
\]
with the minimum of an empty set treated as infinity. If a unit wins, its linear coefficient is one and all smaller addresses give zero. If a pair wins, neither of its two unit coefficients can be one, since either unit would be earlier. Its quadratic contribution is then one, and again no earlier address has a component monomial with nonzero coefficient. This proof also gives the exact first coarse address, if requested, by a first-one search in the selected affine coefficient vector and comparison with the fixed least pair.

Put \(W=\min(V,v_*)\). If the fixed least quadratic pair is below \(W\), define \(U=\varnothing\). Otherwise define
\[
 U=\{H:\ m_j(H)=0\text{ for every }j\text{ with }2^j<W\}.
\]
This is a single masked equality of an affine vector to zero. Both its mask and right-hand side are fixed. It is independent of control, \(q\), and affine sign phase. In the branch \(b_{c,r}=0\) for all \(r\), the guard \(H\in U\) means exactly no disagreement before \(W\). The four initial samples minus \(q\), the eight terminal feedback samples minus \(q\), the phase bit, and the optional affine sample at \(v_*\) give at most fourteen affine profile bits. The control affects the four initial bits only by the known constant \(Cc\). The established retirement procedure now produces every row of the full table.

If \(H\notin U\), each ideal candidate has a discrepancy before the trim regardless of its initial sample values, so all trajectories finish on the three tracks. The same rank bound holds even on \(U\) when the first differing slope coordinate \(d\) is inside the prefix: either a discrepancy already happens at \(v=0\), or the bits at \(v_*\) differ. No rank-four trajectory is hidden in an ill-chosen end clipping.

## Tests showing the carrier and residue readout are needed

For the first example take phase zero, \(C=1\), and \((\lambda_1,\lambda_2,\lambda_3)=(0,1,0)\), so an ideal control \(1\) requires \(J=0\). Let \(J(H,4v+r)=H\cdot v\), an inner product on \(m\ge3\) high and low bits, with \(R=4\cdot2^m\). The ideal control \(1\) survives precisely at \(H=0\); every other input or parameter settles into the three tracks. At \(H=0\) that ideal endpoint is distinct from the three canonical ones, so the plateau rank is four exactly on the singleton \(U=\{0\}\). Even allowing the scalar clock bit to be replaced by an arbitrary quadratic in \(H\), a representation by \(d\) affine profile bits needs \(d\ge m-2\): on the fibre of \(H=0\), a quadratic would have to isolate that point, whose indicator has degree equal to the fibre dimension. Thus an unbounded-codimension guard cannot in general be replaced by constantly many affine profile bits.

For a separate phase-choice example use the same coefficients, \(R=32\), and
\[
 J(H,4v+r)=H(v_1+v_2)+v_1r_1
\]
with one parameter bit \(H\). For ideal control \(1\) the four initial values are zero and both parameters belong to \(U\). The last two coarse indices \(v=6,7\) have the same eight feedback bits for both parameters. Nevertheless the first mismatching coarse index is \(v=2\), and its first residue is two when \(H=0\), zero when \(H=1\). The control therefore joins different tracks. The first extra affine sample at \(v_*\) resolves this distinction.

## Changing carriers and genuine doubles need not force rank two

Here is a different family showing persistent rank three across arbitrarily many genuine doubles and flag changes. Set \(C=0,\lambda_1=\lambda_2=\lambda_3=1\), \(R=4\cdot2^m\) with \(m\ge4\), and
\[
 B(t)=r_1+H_0,\qquad
 J(t)=\sum_{i=1}^{m-2} H_i(v_i+v_{m-1}) .
\]
The crossed low forms \(v_i+v_{m-1}\) are independent and all vanish at the first two and last two values of \(v\). Thus \(J=0\) in the first and last eight slots of every plateau. The strict ideal feedback prescribes \(J=0\), because every four consecutive heads in the strictly alternating two-slot pattern have XOR zero. The high-to-low mixed rank is \(m-2\), and the polar rank is \(2(m-2)\). All initial discrepancy bits are zero, the slope differences vanish, and \(U\) is the set where the selected \(H_i\) with \(i\ge1\) all vanish. Its flag enters and exits arbitrarily many times by adding more high clock bits. Likewise the paired-plateau flags change arbitrarily many times. The affine phase \(H_0\) changes at every plateau boundary, producing a genuine doubled run there.

In singleton interiors the two fixed-control and the toggling trajectories persist under any feedback because two shifts cannot remove three uniform head bits supplied by a reset. At the double and its preparation slots \(J=0\), so the physical feedback is the XOR of the three upper output queue bits. This is their common value whenever that queue is uniform, including on the reset immediately preceding a matched double. The matched fixed-control queue stays uniform, the other fixed control resets to its own queue, and the toggle resets to the uniform old sign and remains uniform during the doubled run before toggling again at the next boundary. The three tracks are distinct at the interior singleton boundaries, hence never merged. This rules out a bounded number of real-double or carrier transitions as a universal reason for rank at most two.

The plateau classification and counterexamples are text proofs. Evaluating arbitrary products of the resulting carrier-augmented packet alphabet is a separate problem.

A [deterministic replay](check-symbolic-plateau.py) compares all 32 outputs and each exact ideal discrepancy address on 1,000 generated quadratic plateaus. It also checks the singleton carrier at dimensions three through six, the equal-edge-sample phase example, and 64 consecutive plateaus joined by genuine doubles in the persistent-track family. [Replay output](symbolic-plateau-replay.log)
