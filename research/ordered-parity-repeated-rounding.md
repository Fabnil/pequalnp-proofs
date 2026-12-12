# A read-count and width tradeoff for exact ordered parity

For \(N\ge2\), choose \(q\ge0\), put \(R=2^q\), and let \(k=\lceil N^{1/(q+1)}\rceil\). There is an input-oblivious ordered branching program for parity of \(N\) bits with width \(O(Rk)\), at most \(R\) reads per bit and \(O(R^2N)\) layers. Every transition is nondecreasing and has adjacent increments at most two. There is a safe fixed-probe coherent-cut version with full-product defect \(O(Rk)\), \(R\) reads per bit in each half, and the same order of horizon. It may be embedded in an arbitrarily wider chain without increasing its absolute defect. Two reads in the suffix suffice for defect \(O(\sqrt N)\). [Exact adaptive read-once bound](asynchronous-state-adaptive-parity.md)

## A signed translation on a grid

Work over the integers, ordering states numerically even when negative. Write \(D_j=2^j\). At level \(j\), a word of sign \(\sigma\in\{-1,1\}\) maps a grid state \(s\in D_j\mathbb Z\) to \(s+\sigma D_j b\), where \(b\) is the parity in its subtree. A level-zero word translates by \(\sigma x\) for its raw bit \(x\). Pad with constant zero leaves to a complete \(k\)-ary tree of height \(q+1\).

At level \(j\ge1\), call the \(k\) children in order with sign \(\sigma\), obtaining \(s+\sigma D_{j-1}r\) with \(r\) the sum of their parity bits. Round in direction \(\sigma\) to a multiple of \(D_j\). The entering value lies on the finer grid, so rounding adds \(\sigma D_{j-1}(r\bmod 2)\). Call the same children with opposite sign in reverse order. Their signed translations subtract the first sum, leaving \(s+\sigma D_{j-1}(r\bmod2)\). Round again in direction \(\sigma\), giving \(s+\sigma D_j(r\bmod2)\). The reverse calls are separately compiled signed translations on the finer grid.

Every level-\(j\) excursion from its initial grid point is at most \(W_j=1+(k+1)(2^j-1)\). The base displacement is at most one. In the step, the absolute offsets at the starts of child calls are at most \((k+1)D_{j-1}\), including the first rounding and the partially undone sum. This gives the recurrence \(W_j=W_{j-1}+(k+1)D_{j-1}\). The second rounding stays between its endpoints. Implement a round to \(D_j\mathbb Z\) by \(D_j-1\) copies of the fixed letter which moves one step in direction \(\sigma\) off the grid and fixes on-grid states. Adjacent increments lie between zero and two, because each displacement is zero or \(\sigma\).

At the root, concatenate positive level-\(q\) calls for its \(k\) children. From zero the result is \(D_qJ\), where \(J\) counts odd children. A final mask tests the parity of \(J\). Excursions are at most \(kD_q+W_q\). Each raw bit occurs exactly \(2^q\) times, as each recursion visits each child once with each sign. If \(\ell_j\) is the length of a call, then \(\ell_0=1\) and \(\ell_j=2k\ell_{j-1}+2(2^j-1)\). As \(k\ge2\), \(\ell_q\le3(2k)^q\), by dividing the recurrence by \((2k)^j\) and summing a geometric series. Also \(k^{q+1}\le2^{q+1}N\), so \(k\ell_q=O(R^2N)\). The schedule uses \(O(\log N+q)\)-bit addresses. Its decoder descends through equal-length child segments and tracks the sign. An active leaf reads only its addressed bit.

## A safe forced readout on every raw input

Use a central band \([-4kD_q,4kD_q]\). Clamp letters to the band and use identity outside it on any wider chain. One-step letters have displacement at most one. Thus the two boundary junctions with the fixed outside states preserve order and adjacent increment at most two. The trajectories used below remain inside the band without clipping by the excursion estimate.

Before the positive root word, run the level-\(q\) calls with negative sign in reverse block order. Probe state zero at the midpoint. Allowed starts are \(D_qv\) with \(0\le v\le k\) odd. Forbidden finishes are \(D_qv\) with \(0\le v\le k\) even. On every input the negative half subtracts \(D_qJ\) and the positive half adds it back on every allowed start, verifying safety. For odd \(J\) the allowed start \(D_qJ\) reaches the probe. For even \(J\) the suffix from the probe reaches forbidden finish \(D_qJ\). Hence every coherent cut gives parity at that address. Each outside state is fixed by the full word, so the defect is at most the band width. Renumbering the band and its origin gives an ordinary finite chain.

## Where the tradeoff applies

Arbitrary endpoint masks are used in this forced-probe construction. Each read occurs \(R\) times in the suffix and \(2R\) times in the whole graph. The case \(R=2\) uses just even upward and downward rounding. The matching lower bound of \(\Omega(\sqrt N)\) for approximate read-once trajectories uses a different argument. For exact read-twice trajectories with no assumption on the word except order preservation, the optimal width remains open. [Approximate read-once width](ordered-parity-average-case.md)

The adjacent increment bound two matters. For nonexpansive letters, with increments at most one, an interior forced probe needs \(\Omega(\sqrt{N\log N})\) defect with unary state-local readers, even with unlimited reads. [Nonexpansive rereads](nonexpansive-parity-rereads.md)

Lean verifies the two signed rounding identities and monotonicity of even rounding. The recursive schedule, excursion and safety are proved above. [Lean](ParityRoundingWord.lean) · [Axiom audit](parity-rounding-audit.log)

## Lower bound for arbitrary fixed read-twice schedules

An exact ordered read-twice program on \(N\) bits has width \(\Omega(N^{1/5})\) even if the reads are interleaved arbitrarily. For each bit take the closed interval between its two reads, or a singleton for a bit read once. Let \(a\) be the largest disjoint family. Fix all other bits and compose each disjoint interval into one letter. The exact read-once bound gives \(a\le w-1\), where \(w\) is the width.

By the interval greedy partition, a common-point family has at least \(N/a\) bits. Drop any bit whose occurrence is exactly at the chosen point, at most one. Each remaining bit has one read on each side, so the restriction yields two scans of \(m\ge N/a-1\) bits. Their orders can differ. The sum of influences is at most \((w-1)(1+w)\sqrt m\), by the read-once scan influence bound and a union bound over starting states of the second scan. Exact parity has total influence \(m\). Hence \(m\le (w-1)^2(w+1)^2\), and \(N\le (w-1)(1+(w-1)^2(w+1)^2)=O(w^5)\). Both restrictions depend only on the instruction schedule. [Scan influence and interval extraction](ordered-mod-bounded-occurrence.md)

Clamping a forced suffix to its displacement band of width \(2H+1\) transfers the bound to the worst-case defect \(H\). The exact square-root construction and this fifth-root obstruction leave a gap in the general read-twice model.
