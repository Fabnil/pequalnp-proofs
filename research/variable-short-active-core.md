# Polynomial evaluation under short affine mode runs

Consider the identity or independent-overwrite closed active core, with \(w\) shifting bits including the feedback bit and an affine activity sign \(B(t)\) after pinning invariant bits. The shift is active when its head is \(B(t)\). Assume all runs of \(B\) in the query have length at most \(w-2\). The core trajectory is evaluable in deterministic polynomial time at binary horizon, even with unrestricted quadratic feedback clock rank. The run bound is allowed to grow with the decoder. This generalizes the fixed-short-run algorithms for sticky guards. [Clock channels](feedback-clock-channels.md) · [Earlier fixed bound](sticky-ladder-short-mode-runs.md)

## First inactive address

Check the initial shifting register against the first \(w\) required head bits. If it fails, simulate until the first inactivity, which occurs within \(w\) steps. Handle queries of length at most \(w\) directly. While the control stays on its active branch, its nonshifting bits are fixed. An entirely active stretch has known template
\[
(B(t),B(t+1),\ldots,B(t+w-1))
\]
at any \(t\) whose next \(w\) letters fit in the stretch. Check the feedback on that template against \(B(t+w)\) for all addresses at which the resulting head test would be inside the query. In the absence of a failure the template is the actual trajectory up to its bounded final tail. At the first failed test the emitted bit is the first bad bit in the queue and reaches the head after \(w\) steps. Jump to the known template at that address and simulate at most \(w+1\) further steps. If no failed test occurs, jump to the last \(w\) letters and evaluate the final suffix directly.

Each local template test is quadratic in the address bits on polynomially many simultaneous carry pieces for \(t,t+1,\ldots,t+w\). Enumerate the low bits modulo a power of two greater than \(w\). All high shifts then differ by at most one, with one carry partition. The shifted address bits are affine on each piece. Thus ordinary bounded-degree interval search finds the first failed test. No assumption on the scalar feedback is needed for this part.

## An exact reset schedule after the first inactivity

In the identity case an inactive step at mode \(b_0\) writes \(1-b_0\) into the first \(w-1\) bits. Subsequent resets occur exactly at the letters with mode \(b_0\). Any intervening run of opposite mode shifts for at most \(w-2\) steps, so its initially uniform prefix still controls the head at the next reset.

In the independent-overwrite case describe a state immediately after a reset by \((c,d)\), where \(d\) fills its first \(w-1\) shifting bits. The next reset occurs at the first address with mode \(1-d\), since an intervening active run is too short to reach the arbitrary last bit. The new type is \((d,c)\). If aligned, \(c=d\), resets recur at all addresses of one fixed mode; if unaligned, their modes alternate and resets occur at the first addresses of successive opposite-sign runs. The first reset address and initial type are computed by direct simulation of that reset. None of these subsequent schedules depends on feedback.

Every word from just after a reset through the next complete reset acts on a single last bit at its two endpoints, with known persistent endpoint types. It is therefore an ordered two-state map, either identity or constant. The number of raw letters in such a word is at most \(w-1\). To evaluate all complete reset-to-reset words, find the last constant one. Its value determines the final endpoint bit, or use the initial reset bit if none exists. Compute endpoints for the known reset schedule and simulate an incomplete final tail directly. The schedule formulas work with clipped runs provided no consecutive active stretch exceeds the stated bound.

## Search the last scalar constant without expanding the schedule

For a possible macro endpoint enumerate its predecessor distance, at most \(w-1\). Check the type and reset pattern using the affine mode at the sampled addresses in that local window, and include the known first reset as an interval endpoint. Use a low-bit modulus \(D\) with \(w+1\le D<2(w+1)\); enumerate the endpoint residue and the high borrow case. The window then lies in at most two high blocks with a common set of free high bits. The finitely many affine time channels of the core require only a constant number of affine values on those free bits. The quadratic channel at each low address is a common pure high quadratic plus a high affine part arising from at most two fixed high patterns and from the low/high cross coefficients. There are at most \(\log_2 D\) coefficient forms for the low coordinates. Thus the full window is determined by one quadratic bit and \(O(\log w)\) affine bits in the free high variables.

Enumerate those values and test their feasibility with interval bounds by Gaussian elimination and one quadratic equation. For each feasible profile the entire \(O(w)\)-letter word is known. Evaluate it on the two endpoint inputs and test whether their last outputs agree. This decides occurrence of a scalar constant in the queried interval in polynomial time. Binary search gives the latest such macro. The final reset address alone is found by testing its affine schedule, and the recovery above computes the trajectory.

This proof uses unbounded \(w\) and feedback of arbitrarily high quadratic clock rank. At run length \(w-1\) the schedule argument fails in an ordered example: a reset can leave two possible last bits, one completing the entire future head template and staying active indefinitely and the other producing repeated inactivity. [Sharp adjacent-endpoint example](sticky-ladder-variable-short-runs.md)
