# A polynomial evaluator for the periodic rank-four width-32 example with genuine doubles

Let \(R\ge8\) be a power of two. Write the time as \(t=RH+u\), with high packet index \(H\) and low offset \(0\le u<R\). The width-32 raw state has control \(c\) and a four-bit register. At sign \(e=B(t)\) its independent-overwrite update shifts if the head is \(e\), preserving control. An inactive input writes new control \(1-e\) and the three upper register bits equal to the old control. Let the physical feedback be
\[
 J(H)+c'+y'_2,
\]
where \(c'\) is the new control, \(y'_2\) is the middle of the three upper register outputs, and \(J\) is any quadratic polynomial of the high packet index over \(\mathbb F_2\). Suppose
\[
 B(RH+u)=E(H)+u_1
\]
for affine phase \(E\) and the low bit \(u_1\) of weight two. This is a jointly quadratic ordered decoder, and the physical horizon and query bounds are binary. Exact endpoints have a uniform polynomial-time evaluator, including arbitrary polar rank of \(J\) and arbitrary allowed phase changes. When \(E\) changes, the sign does double a genuine run at the packet boundary.

This includes the feedback taps \(C=1,(\lambda_1,\lambda_2,\lambda_3)=(0,1,0)\) in the [persistent rank-four example](width32-rare-double-polar-compiler.md#an-obstruction-when-the-strict-low-feedback-is-affine). At fixed \((E,J)\) both complementary packet choices can have rank four. The evaluator uses rank loss across phase changes, not rank loss in those individual packets.

## The four packet maps

Inside a packet \((E,J)=(e,j)\), repeat the four raw letters with signs \(e,e,1-e,1-e\). Call their ordered product \(P_{e,j}\). [Lean](PeriodicRankFourDoubles.lean) verifies that \(P_{e,j}^3=P_{e,j}^2\), so for any full packet length \(R\ge8\) the raw map is \(A_{e,j}=P_{e,j}^2\). There are four ordered image points for each label. In lexicographic label order \(00,01,10,11\), the sorted images are
\[
 (0,15,19,25),\qquad (1,3,12,31),\qquad
 (0,19,28,30),\qquad (6,12,16,31).
\]
Lean verifies that every output lies in these lists and that each listed point is fixed by its own packet map. The latter follows from the equal-label ordinal bridge. Thus all four lists are exact.

Encode the state at each packet boundary by its ordinal in the preceding packet image. The bridge from one label to the next maps that ordinal into the new image. Its four output ordinals, in the same row and column order, are
\[
\begin{array}{c|cccc}
 &00&01&10&11\\\hline
00&0123&0233&0111&0222\\
01&0113&0123&0003&0013\\
10&0233&0333&0123&0223\\
11&1113&2223&0013&0123
\end{array}
\]
where each string is a four-point nondecreasing map. The finite tables are checked in Lean.

For a constant phase \(e\), discard equal-label bridges since they are identities. The remaining bridges flip the bit \(J\). Any three consecutive flips have the same composite as the first flip by the Lean-checked identity. Thus the full constant-phase product is determined by the first value of \(J\), its last value, and whether any change occurred. If there was at least one flip and the first and last values agree, use two flips. If they differ, use one flip. If there was no flip, the product is just the first raw packet map. This computes the action on **all** raw input states, by applying the first raw packet and then the ordinal bridges.

## Two phase flips suffice for rank two

At a phase flip from \(e\) to \(1-e\), the adjacent bridge already has rank at most two unless the two values of \(J\) agree and equal the new phase \(1-e\). For two consecutive phase flips, if both bridges have rank three then the common value prescribed by the second differs from that prescribed by the first. Some colour flip must occur in the intermediate constant-phase word. Its first colour flip, following the first phase flip through only identities, gives a two-bridge product of rank at most two. This is the other rank identity checked in Lean. Thus any packet word containing two phase flips has raw product rank at most two.

If \(E\) is nonconstant, let \(K\) be the weight of its least supported bit in the high packet index \(H\). Each aligned interval of \(4K\) packets has signs in its four \(K\)-subblocks either \(e,1-e,e,1-e\) or \(e,1-e,1-e,e\). There are always at least two phase flips, so each such frame has rank at most two. If \(E\) is constant, the preceding constant-phase calculation suffices for all full packets without introducing frames.

## Search adjacent frame tables without expanding the clock

A frame consists of four constant-phase subblocks. Its product table is completely determined by the first and last value of \(J\) in each, the phase there, and the flags that say whether \(J\) stayed constant. Fix these finitely many bits. To verify constancy at the proposed value on a full aligned subblock, it suffices to test its low zero, unit, and pair coordinates. To verify nonconstancy, some such test must differ from the value at zero; select its index from the polynomially many samples. The end values use additional fixed samples.

For a variable frame index \(g\), every test in the frame is a quadratic polynomial in its high index with the same pure quadratic part. For two adjacent frames \(g,g+1\), split the increment's carry position. The remaining free bits occupy the same positions in both addresses, so the samples in both frames still share their pure quadratic part. Their differences are affine. Impose the affine phase tests and sample equations, decompose numerical bounds into dyadic cubes, and solve the affine system with at most one surviving quadratic equation. This is a polynomial-time feasibility test for any prescribed pair of adjacent frame tables in an index range.

Find the latest rank-one frame if there is one. Otherwise start from the supplied state at the first frame. In the remaining case, all full frames have two-point images. For any adjacent pair, the later frame either merges the first image or carries its two points injectively and hence preserves their ordinals. Find the last merging pair by the adjacent-table feasibility check and binary search. Its written ordinal persists through every subsequent pair. If there is none, carry the actual ordinal after the first frame. Decode with the last frame's known table.

A clipped frame at a query endpoint meets at most four constant-phase subblocks. On a clipped subblock, compute the first and last values of \(J\) and test constancy by dyadic subcube interpolation. A clipped original packet is itself a repeated four-letter physical word with only clipped end letters, so use repeated squaring and direct evaluation of up to six end letters. These endpoint procedures use polynomial time in the binary address lengths. The full algorithm therefore evaluates arbitrary binary suffixes and their canonical safe cut labels.

The eight declarations checked in Lean concern the local periodic and ordinal tables. The frame and search arguments above are textual. [Axiom audit](periodic-rank-four-doubles-audit.log)
