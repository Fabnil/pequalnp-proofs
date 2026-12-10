# At most five images after two queue lengths of independent overwrite

Order the states \((c,y)\in\{0,1\}\times\{0,1\}^n\) numerically, with the control \(c\) first and the head of \(y\) next. Take \(n\ge1\). A letter at time \(t\) has a sign \(e_t\) and an arbitrary Boolean function \(D_t\) of the state. If the head equals \(e_t\), retain \(c\), shift the queue towards its head and append \(D_t(c,y)\). Otherwise write \((1-e_t,c^n)\), where \(c^n\) denotes the uniform queue.

**Theorem.** Every word of at least \(2n\) such letters has image size at most five. For \(n\ge2\) there are words attaining five at every positive length, even with an alternating sign and an affine clock-only append bit. When circuits describe \(e_t,D_t\) at binary addresses, exact endpoint evaluation is uniformly in \(\mathsf{FP}^{\Sigma_4^{\mathsf P}}\). This counts the state and clock bit lengths, circuit description lengths, and query endpoints.

Each letter is nondecreasing. For sign zero the four control/head blocks in order have outputs in \(\{0\}\times\{0,1\}^n\), at \((1,0^n)\), in \(\{1\}\times\{0,1\}^n\), and at \((1,1^n)\), respectively. In an active block the shifted tail precedes the appended bit, so distinct tails remain in order. Complementing bits gives the sign-one case.

For the [raw independent-overwrite form](high-rank-feedback-fibres.md), let the queue have length \(w=n+1\) and let the last output bit factor through the upper output. After the first raw letter the current last bit is its value on the preceding upper image. Drop that bit and use its value as the append in the shortened update. Every raw word of length \(2n+1\) therefore has at most five images. The same oracle bound evaluates the exact raw endpoint, including the last bit by evaluating its decoration at the preceding letter. This covers the [128-state pure-clock cubic construction](pure-cubic-clock-sat.md) and also arbitrary circuit-indexed signs and decorations in the same update form.

## A long run followed by an opposite sign

Fix a segment of \(L\ge n\) slots of sign \(e\), followed by one slot of sign \(f=1-e\). Label the slots from zero and put \(\delta=L-n\). A failure while the control is \(f\) enters \((f,f^n)\), which is fixed for the rest of the sign-\(e\) run.

If control \(e\) first fails at slot \(\tau\), the new state is \((f,e^n)\). For \(\tau\ge\delta\) there are fewer than \(n\) remaining letters of sign \(e\). These letters are all active and the head is still \(e\) in the first slot of sign \(f\). That slot sends all such trajectories to \((e,f^n)\).

For \(\tau<\delta\), any further failure locks the trajectory in \((f,f^n)\). If there is no further failure, all of the final \(n\) head tests of sign \(e\) pass, so the state at layer \(\delta\) was \((f,e^n)\). Consecutive active slots test the entire initial queue in its order. An input starting with control \(f\) also either locks or reaches \((f,e^n)\) at \(\delta\). The remaining possibility is initial control \(e\) and no failure in the entire run, which fixes the initial queue to \(e^n\). The four possible endpoint classes are therefore the locked class, the late flips, the continuation from \((f,e^n)\) at \(\delta\), and the single never-failing matching-control input.

## All earlier runs are short

It suffices to consider a word of length \(T\ge2n\) in which every nonfinal run has length less than \(n\). Otherwise the preceding four-image argument applies to a subword, and adding factors cannot increase its rank. Let the last run have sign \(e\) and start at layer \(h\). At most two inputs stay active in all of the first \(n\) slots, since the signs there prescribe their queue. Account for those inputs separately.

The other trajectories have failed before layer \(n\). If the first failure occurs in one of the short preceding runs, its old control determines its type.

- If the old control differs from the sign, the reset writes that control uniformly and retains it. The trajectory stays inactive throughout the rest of that sign run. A run of the control's sign is active and too short to consume its initial uniform queue, so the trajectory returns to an inactive reset at the next opposite-sign run. At layer \(h\) the trajectories of fixed control \(e\) were reset on the last preceding slot and all have state \((e,e^n)\). Those of control \(f\) enter with head \(f\) and lock at the first slot of the final run.
- If the old control equals the sign, the reset writes that sign uniformly and flips the control. The next sign run begins with the old sign at the head and the new sign at control, so it fails at its first slot and flips again. This repeats at every subsequent boundary. Every such trajectory enters state \((f,e^n)\) at layer \(h+1\).

A trajectory first failing in the final run before layer \(n\) either locks or enters \((f,e^n)\) at a layer at most \(n\). If \(h+1>n\) then none of these first failures occur in the final run. In that case the only flip injection under consideration is at \(h+1\), from the preceding-run trajectories. Otherwise all the flip injections are at or before layer \(n\). Any such trajectory that avoids a subsequent failure must have state \((f,e^n)\) at layer \(n\), because its next \(n\) head tests all pass. Thus the flip injections contribute at most one surviving endpoint in addition to the common lock. Counting also the one fixed-control \(e\) entry at layer \(h\) and two inputs active through the first \(n\) slots gives five images.

The [exhaustive image replay](check-overwrite-image-ranks.py) at queue length three gives maximum image sizes \(10,7,6,6,5,5\) after one through six slots. In particular, a general five-image bound after only \(n+1\) slots would be false. The replay enumerates reachable image sets and every possible append choice for their active states.

## Five persistent trajectories

Let \(n\ge2\), choose \(e_t=t\bmod 2\), and append \(e_{t+n}\) independently of the state. Both inputs whose queue starts as \((e_0,\ldots,e_{n-1})\), one per control, stay active indefinitely. The two fixed-control types and the alternating type can all be initialized from the first sign. At the end of a slot of sign \(e\), these three states are
\[
 (1-e,(1-e)^n),\qquad (e,e^{n-1}e_{t+n}),\qquad (1-e,e^n).
\]
The two active queues are alternating and start with \(1-e\). The active state of control \(e\) has a different head from the fixed-control state of that control, and the other active state differs from both uniform queues in its control. All five remain distinct. For the raw zero-tap form choose the preceding decoration \(J(t-1)=e_{t+n}\) and initialize the last bit accordingly. The required raw clock is still affine.

## Endpoint computation and simulation obstruction

Partition the supplied binary interval into aligned blocks of length equal to the least power of two at least \(2n\), plus clipped ends. Each block has polynomial length, so its action on a supplied state can be computed directly. List its sorted image by binary search on states for the first input whose output exceeds the last listed value. The list has at most five elements. Between adjacent blocks, decode the ordinal in the earlier image, apply the current block and encode in its image. Pad to five ordinals by repeating the largest image point, and encode to the first matching ordinal. The resulting word is ordered on five states and has a polynomial-time indexed decoder. The [rank hierarchy for ordered products](ordered-rank-upper.md) then gives the claimed \(\mathsf{FP}^{\Sigma_4^{\mathsf P}}\) bound. In the raw version use blocks of length at least \(2n+1\).

The theorem excludes any fixed-width simulation by this update form that preserves six distinct representatives across arbitrarily long words. Even an arbitrarily long sequence of simulated identities would require six trajectories to remain distinct. For safe graphs with a polynomial-time terminal test, evaluating the suffix from a vertex gives its label in the canonical coherent cut. PSPACE-hard evaluation of either exact endpoints or forced labels in this model would therefore imply \(\mathsf{PSPACE}=\mathsf{PH}\).

Lean checks the active-queue characterization, uniform prefixes and coalescence of injections in a surviving final run, including the four-image theorem for a long run followed by the opposite sign. The two-length bound and the hierarchy transfer use the written case analysis above. [Lean](OverwriteImageBound.lean) · [Axiom audit](overwrite-image-bound-audit.log)
