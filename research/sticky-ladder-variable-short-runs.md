# Variable short mode runs in mixed sticky ladders

Take the \(B\)-guard or \(G\)-guard of a [mixed sticky active ladder](mixed-sticky-active-ladder.md), with rows below the highest and above the last all active. The valid \(q\)-bit binary clock uses \(0\le t<T\). Let \(w\) be the length of the shifting active register, equal to \(s\) in the \(B\)-guard and \(s-1\) in the \(G\)-guard. Suppose every maximal constant run of the affine highest AND/OR mode has length at most \(K\le w-2\). There is a uniform deterministic polynomial-time algorithm for suffix trajectories and safe cuts. The bound \(K\) can grow with the state length, the horizon is binary, and the joint degree is at most two over \(\mathbb F_2\).

The clock does not need to supply \(K\): use \(w-2\) under the promise. The polynomial bound does not enumerate the mode runs. The extension from fixed \(K\) comes from locally enumerating a short **affine profile** of an \(O(K)\)-letter reset segment, instead of symbolically composing \(O(K)\) quadratic maps.

## The whole letter reads only a constant number of clock channels

Let \(p\) collect the shallow raw fields. In the \(B\)-guard case \(p=(B,G,z_0)\), while in the \(G\)-guard case \(p=(B,G,z_0,z_1)\), where \(z_0,z_1\) are the most significant tail bits. Missing coordinates can be omitted. By the [deep-derivative restriction](mixed-sticky-active-ladder.md#deep-feedback-slopes-cannot-be-clock-selected), the derivative of the last output in any deeper bit \(z_i\) is a constant \(c_i\) on active inputs and zero on inactive inputs. Thus its dependence on the deep bits is exactly
\[
 \mathrm{active}(B,G,m(t))\sum_{i\ {\rm deep}} c_i z_i.
\]
The remaining part, obtained by setting deep bits to zero, is
\[
 Q(p)+\sum_{\nu}\lambda_\nu(t)p_\nu+\eta(t).
\]
Here \(Q\) is fixed state-quadratic, each \(\lambda_\nu\) is affine in the clock, and \(\eta\) is one quadratic clock polynomial. The upper ladder formulas depend on \(t\) only through the affine mode \(m(t)\). Consequently the entire letter is determined by at most five affine clock bits, including \(m(t)\), and one quadratic clock bit. This holds on all raw states, including inactive inputs and arbitrary last bits.

## The first inactive step

This search does not use the short-run promise. The [weighted active-run algorithm](sticky-ladder-short-mode-runs.md#locate-the-first-inactive-step) can be used. Here are the alignment and endpoint details.

At query address \(t_0\), an active shift needs its head to be \(g(t)=1-m(t)\). If there are at most three letters, simulate directly. Otherwise check whether the first three initial register bits equal \(g(t_0),g(t_0+1),g(t_0+2)\). If they do not, a first inactive step occurs within three direct steps, since until inactivity those three initial bits reach the guard in order. In the \(G\)-guard the high bit outside the shifting register is fixed during activity.

Assume the three initial comparisons hold. For a hypothetical active run use the prescribed leading triple \(g(t),g(t+1),g(t+2)\) at every address, and evolve the remaining tail using the fixed matrix \(M\) of its shift and deep feedback, with forcing determined by these leading bits and the clock. This forcing is quadratic in the bits of the three fixed shifts of the absolute address. At step \(j\), the first tail bit must equal \(g(t_0+j+3)\) for the next leading triple to be correct. Search only over \(j\) for which \(t_0+j+3<T\), or before the selected endpoint if the query has a shorter horizon.

Prior to the first failed comparison the hypothetical raw state is the actual raw state, by induction on its shifts. A failed comparison at step \(j\) puts the bad bit into the last of the three leading positions at step \(j+1\). It reaches the guard at step \(j+3\). Thus recover the hypothetical state at \(j\) and simulate the next four letters or until the endpoint. If no such failure is found, recover the state three layers before the endpoint and simulate the remaining letters. If there is no remaining tail, the comparison is between the appended bit itself and \(g(t_0+j+3)\), and is a direct bounded-degree test on the nearby shifted addresses.

For a nonempty tail, the weighted span test in the earlier short-run note applies without a dependence on \(K\). The linear recurrence is the sum of the homogeneous term and of \(M^{j-1-h}\) times the scalar forcing at \(t_0+h\), over \(0\le h<j\). Scan \(j\) least-significant-bit first, summing over bits of \(h\), and track the borrow of \(j-1-h\) and the constant number of addition carries for the required clock shifts. A tensor of matrix entries and monomial features of the generated clock bits updates linearly for each branch. The feature degree and number of carries are constant. The final zero borrow selects exactly \(h<j\). A linear readout obtains the mismatch bit, and spans over dyadic blocks decide whether any mismatch exists in an address interval. Binary search finds the first. [Weighted mismatch construction](time-varying-fresh-high.md)

## Reset addresses do not depend on the surviving bit

After an inactive step, the first \(w-1\) bits of the shifting register are fixed equal to a bit \(c\). Only its last bit may be arbitrary. During at most \(K\) active shifts, there are still \(K+1\le w-1\) fixed initial bits to reach the head at the active steps and at the first return of the reset mode. Hence the guard cannot be affected by the arbitrary last bit before the next scheduled reset. The same argument applies again after the next reset.

- In the \(B\)-guard, an inactive step of mode \(a\) writes all its upper bits equal to \(a\). The future reset addresses are precisely the future ticks of mode \(a\).
- In the \(G\)-guard, write \((B,c)\) for the type after an inactive step, with the preserved highest bit \(B\) and the repeated lower prefix \(c\). The next reset is the first tick of mode \(c\), and it sends the type to \((c,B)\). If \(B=c\), resets are the ticks of one fixed mode. If \(B\ne c\), all resets after the first occur at the starts of the subsequent mode runs.

The incomplete tail after the last reset has length at most \(K\), as does the active part of any reset segment. A complete reset-to-reset word has length at most \(K+1\). From one reset endpoint to the next, both choices of the old last bit have the same known high fields at the new endpoint. The last-bit map is ordered, hence identity or constant.

## Test an unspecified local word in polynomial time

We seek, for example, whether there is an address \(v\) in a requested interval whose immediate predecessor reset is \(u\) and whose reset-to-reset last-bit map is constant. Enumerate \(\Delta=v-u\) between 1 and \(K+1\). The map is the word of \(\Delta\) letters at coordinates \(u+1,\ldots,u+\Delta\), acting on the state immediately after reset \(u\).

Check the reset schedule as follows. For the fixed-mode schedules, both \(u\) and \(u+\Delta\) must have the known reset mode, and the intermediate addresses must have the opposite mode. For the alternating reset schedule in the unaligned \(G\)-guard, \(u\) is either the first reset reference address or satisfies \(m(u-1)\ne m(u)\), the intermediate modes equal \(m(u)\), and \(m(u+\Delta)\ne m(u)\). Impose \(u\) no earlier than the first actual reset and \(u+\Delta<T\). In either schedule these conditions describe exactly consecutive resets, so evaluating the word on both known old endpoint states suffices.

Choose a power of two \(L\ge K+3\), with \(b=\log_2 L=O(\log(K+2))\). Enumerate the low \(b\) bits of \(u\). Every sample from \(u-1\) through \(u+\Delta\) then lies in at most two adjacent \(L\)-blocks, since \(\Delta+1<L\). The first clock boundary case simply omits \(u-1\). In a crossing case partition the high block index by the trailing carry or borrow length. On each of the \(O(q)\) cases, all sample addresses share a free high prefix \(H\) in the same coordinate positions. Their other high bits are one of two fixed tails, and their low \(b\) bits are fixed per sample. Any required interval bound on \(u+\Delta\) restricts \(H\) to a numerical interval. Further decompose that interval into dyadic subcubes and absorb their fixed bits into the same description.

For each affine clock channel its linear part on \(H\) is the same at every sample. Hence all affine channels of the local word require only the fixed number of high linear forms from the global channel description. For the quadratic channel, expand at each sample:

- Its pure quadratic part \(Q_H(H)\) is the same at every sample.
- Coupling to the fixed low bits uses at most \(b\) linear forms in \(H\), one per low coordinate, weighted by that sample's fixed low bit.
- Coupling to the fixed high tail and any common linear terms uses at most two additional linear forms in \(H\), one per sampled high block.
- Everything else is a known constant for that sample.

Thus there are \(b+O(1)\) affine quantities and one quadratic quantity on \(H\) that determine **all** letters in the sampled segment. Enumerate their Boolean values, only \(2^{b+O(1)}=\operatorname{poly}(K)\) profiles. Their feasibility is an affine system plus one quadratic equation. Eliminate the affine equations, substitute an affine parametrization, and test whether the required quadratic value occurs on its full parameter cube. A quadratic is identically zero exactly when its zero, unit and two-coordinate samples are all zero, which gives the existence test after complementing to the desired value.

For each feasible profile, recover all sampled channels exactly. Verify the schedule and simulate the \(\Delta\) letters on the two known endpoint states; compare their resulting last bits. This costs polynomial time even though the composed polynomial itself might have growing degree. Finding the latest feasible constant event is now binary interval search. After it all complete reset maps are identities, so its reset bit value determines the bit at the final complete reset; in the absence of a constant event use the bit at the first actual reset. The last reset address follows by interval search on the schedule alone. Simulate the bounded incomplete tail directly.

This gives the claimed polynomial bound because \(K\le w-2\le s\), even if the mode has exponentially many runs.

## Sharp failure of the payload-independent schedule at length \(w-1\)

For the \(B\)-guard, set \(K=2^k\ge2\), \(w=s=K+1\), and take \(m(t)\) to be clock bit \(k\), alternating in runs of length \(K\). Choose the last row
\[
h_t=G+B+m(t).
\]
This is affine. On inactive inputs \(B=m(t)\), the last row is \(G\), which is increasing on the collapsed inactive endpoint. On active inputs, the upper prefix is injective, so the last row may be \(1-G\). Thus these are valid ordered joint-quadratic letters.

At time \(K-1\) in mode zero, both inactive endpoints \(0^K b\), \(b=0,1\), are attained by choosing the raw \(G\) bit \(b\) with \(B=0\). From layer \(K\), both trajectories stay active for the full mode-one run of \(K\) steps. When mode zero returns, the original last bit has reached the guard. The \(b=0\) trajectory is inactive and the \(b=1\) trajectory is still active, so the reset addresses genuinely depend on the surviving bit at \(K=w-1\).

In fact the trajectories remain distinct as long as there are more runs. The endpoint \(0^K1\) at layer \(K\) matches the whole length-\(w\) window of future required heads \(g=1-m\). Since \(g(t+w)=1-g(t+1)\) and the active output is \(1-G\), this exact window is preserved forever on that trajectory. The other endpoint \(0^K0\) reaches the return to mode zero with head zero. It resets at every tick of that zero run, and since \(K\ge2\) it finishes the run back at \(0^K0\): after the first reset the bit \(G\) is zero, so all later reset bits there are zero. The pattern repeats for arbitrarily many runs. This shows both the sharpness of the explicit schedule threshold and the failure of bounding the number of renewals above it. It does not give a lower bound on evaluation complexity for the medium regime.

Lean checks the two-block window bound, agreement of every local quadratic sample from the common profile, and the mode-shift feedback identity in the separating example. The full scheduling and trajectory algorithms are written proofs. [Lean](StickyModeWindows.lean) · [Axiom audit](sticky-mode-windows-audit.log)
