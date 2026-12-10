# Packets across a higher sign change

Consider the canonical independent-overwrite core with a raw register of length \(w\), shortened length \(n=w-1\), and affine activity sign. Suppose its least supported bit has weight \(M\), its next supported bit has weight \(R\ge 4M\), and \(M<n<2M\). Group physical letters into full aligned packets of length \(2R\). Every such packet has rank at most four. If either of its complementary feedback colours has rank at least four, the other has rank at most two.

On the first and second aligned \(R\)-halves, the internal sign runs have length \(M\) and alternate strictly. The second half has the opposite starting phase from the first, since the bit of weight \(R\) is set there. As \(R\) is a multiple of \(4M\), the last run of the first half and the first run of the second half have the same sign. Including their preceding and following runs gives an interior \(e^M f^{2M}e^M\) packet. The [central double lemma](width-thirty-two-central-double.md) applies to it. It has rank at most four, and if the entire word has rank four in one colour, that subpacket must already have rank four in that colour. Its complementary subpacket then has rank at most two. Prepending and appending the remaining letters of that colour cannot raise this rank.

A single \(2R\)-packet can be evaluated in polynomial time without a bound on \(R\) in unary. Each \(R\)-half separately has every same-sign run of length at most \(M\le w-2\). The [short-run endpoint compiler](variable-short-active-core.md) applies to the two halves, including their supplied initial states and the clock values of the prescribed packet label. This also works for a query clipped within a packet: split at its middle if necessary and evaluate the strict-alternation pieces. Exact packet images have at most four points and can be listed by ordered binary search using this pointwise evaluation.

Write the quadratic feedback on the packet address as
\[
  J(H,u)=q(H)+K(H)\cdot u+Q_0(u),
\]
with high index \(H\), low packet offset \(u\), affine \(K\), and fixed pure low quadratic \(Q_0\). Let \(r\) be the span dimension of the linear parts of \(K\)'s coordinates and the affine high sign. A basis of these linear forms gives an \(r\)-bit profile which reconstructs all low slopes and the initial sign. The scalar bit is \(q(H)\). Thus the [opposite-low-rank compiler](opposite-low-rank-alternative.md) evaluates this packet sequence in polynomial time for bounded \(r\), and in quasipolynomial time for \(r=O(\log N)\). Neither result needs a bound on the length of the strict halves in unary or on the polar rank of \(Q_0\).

For the width-32 register \(w=4\) and \(M=2\), this closes the case where the sign omits weight four and includes weight eight: then \(R=8\), so a \(2R\)-packet uses four low bits and a bounded profile. Together with the central double itself this gives polynomial time for either of the first two possible higher supported bits. A constant-phase strict region can already be handled directly by the short-run compiler. More general clocks with a later higher bit and unbounded mixed span remain outside this consequence.

When canonical fibres arise only after the high-rank split, first treat low-polar cubes by the existing [low-rank compiler](low-polar-full-decoder.md). Apply this result on the high-polar aligned cubes that admit full packets, using their fixed higher sign values and transferred initial states. A cube too short for a full packet stays within one of its strict halves, or is handled by the same clipped routines.

This proof is analytical. It uses the central-subpacket rank bound and does not require a new finite table.
