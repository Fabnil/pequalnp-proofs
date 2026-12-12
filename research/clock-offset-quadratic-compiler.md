# A polynomial compiler for quadratic transitions with clock-only output offsets

Let \(s\) be the number of state bits on the full numerical chain. The \(q\)-bit binary clock uses the initial interval \(0\le t<T\le 2^q\), with \(T\) supplied in binary. At every valid address the letter is
\[
F_t(x)=C(x)\oplus e(t),
\]
where \(C\) is a fixed quadratic Boolean map over \(\mathbb F_2\) and the clock coordinates of \(e\) have bounded degree. Every \(F_t\) is nondecreasing on the complete raw chain. There is a uniform deterministic polynomial-time algorithm for any suffix trajectory, with binary horizon and no rank promise. In particular it evaluates the canonical suffix-safe cut. Joint degree two is the special case in which the time-only offsets have degree at most two. The theorem allows arbitrarily many changing output coordinates.

Equivalently, among joint-quadratic decoders the theorem covers those with no mixed clock-state monomials. A preserved parameter field can be fixed at the queried input before applying the result to the remaining state. If either the clock interval or requested suffix is empty, the initial state itself is the answer.

## Removing the changing positions from the image

Absorb the offset at the first valid address into \(C\), so that \(C\) is ordered. Let \(S\) consist of coordinates in which the offset takes at least two values on the valid addresses. Take two distinct points of \(\operatorname{im}(C)\). The highest coordinate in which they differ cannot lie in \(S\), since some clock offset would reverse their order at exactly that coordinate. Therefore deleting all coordinates of \(S\) from \(C\) gives an ordered rectangular map \(G\), and the deletion is injective on \(\operatorname{im}(C)\).

For every deleted position, its value in \(C(x)\) is determined by the higher retained output prefix. Indeed, if two static images agree on those retained coordinates, then the highest differing coordinate cannot lie above or at the deleted position unless it too is retained there. A state reached by a letter consequently has a reconstruction rule: each deleted bit is this function of its higher retained prefix XOR its offset at the preceding time.

For \(r\) highest retained output coordinates of \(G\), the rectangular influence bound at degree two shows dependence only on the highest \(\min(s,r+1)\) raw input bits. This bound concerns the order of the projected image and does not require the retained positions to be consecutive in the original output. [Rectangular influence](ordered-rectangular-influence.md)

If \(S\) is empty the fixed-letter stabilization algorithm applies. Otherwise, write the raw state prefix as \((y,a,z)\), where \(a\) is the highest deleted bit, \(y\) is the prefix above \(a\), and \(z\) is the contiguous retained part below \(a\) down to the second deleted bit, or to the bottom if there is no second deleted bit. The preceding bound implies that the next \(y\) depends only on \((y,a)\), and the next \(z\) depends only on \((y,a,z)\). In particular, the rectangular map
\[
P(y,a):=C_y(y,a,\text{any lower field})
\]
is well-defined, fixed, ordered and quadratic. The analogous \(C_z\) is independent of all input positions below \(z\).

On the image of a preceding valid transition, the actual \(a\) is
\[
a_t=\kappa(y_t)\oplus e_a(t-1).
\]
The Boolean function \(\kappa\) is the static value of the deleted bit of \(C\) at the given higher output prefix. To evaluate it at a realized prefix \(y\), binary-search the ordered map \(C_y\) on all raw inputs for the least preimage of \(y\) and read \(C_a\) there. The value is constant throughout that fiber by the image argument. An unattained prefix can use any convention. First evaluate the first queried letter directly, so the feedback formula is used only after an actual letter has run. If \(y\) is empty, \(\kappa\) is a single constant.

## A fixed ordered update with feedback into one low bit

We use the structural classification for a fixed ordered quadratic rectangular update \(P(y,a)\), with the external bit \(a\) below all persistent \(y\) bits. Here the input may be \(\kappa(y)\oplus c(t)\), with \(\kappa\) any polynomial-time function, and \(c\) a bounded-degree clock bit. The classification is about the raw map \(P\), so substituting this feedback does not change it. We show that the high trajectory can be decomposed into a polynomial number of explicitly simulated steps, at most two long constant active stretches, and at most one final period-one or period-two inactive stretch. [Active fresh-low structure](active-fresh-low-structure.md)

If the fresh-bit derivative vanishes, \(P(y,a)\) is a static ordered quadratic self-map of \(y\). Simulate until its polynomial-time stabilization, then use its constant tail. This case is inactive since \(P\) ignores \(a\). [Quadratic iteration bound](quadratic-state-iteration.md)

Otherwise the classification writes \(y=(u,b,v)\) with active condition \(b=B(u)\). During an active run, the high field \(u\) stays fixed and the low word \((b,v)\) shifts left, appending \(a_t\). Let \(w=1+|v|\). If an active run lasts \(w\) steps, the original low word has been shifted out. Any non-\(B(u)\) bit then in the word reaches the control position within \(w\) further steps, or the run ends earlier. Simulate those steps directly when the word is not all \(B(u)\). If the word is all \(B(u)\), the whole state is constant until the first supplied bit different from \(B(u)\). While the state is fixed, this test is just \(c(t)\ne B(u)\oplus\kappa(y)\), with a constant right-hand side. Find its first occurrence by binary search and bounded-degree zero testing on aligned binary subcubes. For the lagged offset \(e_a(t-1)\), translate the tested numerical interval by one. After a first different supply, simulate at most \(w\) further steps to reach inactivity or finish the query.

The inactive update gives the required small bound on the number of runs. If the high quotient is the identity, \(B(u)\) stays fixed and the reset word \((1-B(u))^{w}\) is permanently inactive. In the quotient overwrite case only the last high bit \(c\) can change, with the rest of \(u\) fixed.

- If \(B(u)=c\), an inactive step sets the low word to \((1-c')^{w}\). Inactivity is permanent and thereafter the update of \(c\) is autonomous on two values. After a bounded transient the state has period at most two.
- Otherwise \(B(u)\) is independent of \(c\), hence constant on this trajectory. An inactive update writes \(c'=1-B(u)\) and the low word \(c^{w}\), using the *old* \(c\). When old \(c=1-B(u)\), this is already the permanent inactive state. When old \(c=B(u)\), it starts one further active run. Its next inactive step is permanent since \(c\) is held fixed at \(1-B(u)\) in the second run.

All inactive updates ignore the substituted fresh bit. Thus the claimed segmentation follows with the same bounds even when \(\kappa\) is nonlinear. A final interval lying partly before the first inactive state is handled by stopping the simulation or mismatch search at its endpoint.

## Evaluate the retained interval between the first two offsets

Use the segmentation above for \(y_t\), with \(c(t)=e_a(t-1)\). On explicitly simulated high steps evaluate \(z\) directly. On a long constant active stretch, both \(y_t\) and the actual \(a_t=B(u)\) are fixed for all its unchanged transitions. Hence the \(z\) transition is a fixed ordered quadratic self-map, and its long power is evaluated by stabilization. If a different fresh bit starts a departing segment, treat that transition and the bounded delay explicitly.

On an absorbing inactive stretch, \(y_t\) has period at most two after the explicit transient. Now \(P(y_t,a)\) is independent of \(a\) for each \(y_t\) used. The \(z\) map \((a,z)\mapsto C_z(y_t,a,z)\) is therefore ordered even across different \(a\)'s: the higher \(y'\) outputs agree, and the ordered retained projection compares the \(z'\) outputs next. The two possible \(y_t\) values are affine in the least significant bit of the absolute forward address, so the \(z\) kernel is degree at most two jointly in that address and the state \((a,z)\). Define the artificial fresh high overwrite at step \(t\) to be
\[
\tau(t)=\kappa(y_{t+1})\oplus e_a(t).
\]
This is bounded degree in the absolute clock bits since the first term has period at most two. The overwrite uses \(y_{t+1}\) in the known period, so it has no lagged argument. Initialize this artificial decoder with the actual value of \(a\) at the first step of the segment. The joint-quadratic fresh-high compiler evaluates its entire binary-length product. To use that compiler on a segment, extend the two inactive \(y\) values periodically throughout the clock prefix up to the segment endpoint, then query its suffix from the segment start. The extended letters are ordered for the same reason. [Time-varying fresh-high compiler](time-varying-fresh-high.md)

This gives the exact upper raw prefix \((y,a,z)\) at any target layer. The empty \(y\) case is a single absorbing constant segment, and the empty \(z\) case needs no lower-product query.

## Bounded memory after the second offset

If there is no second deleted bit, the upper prefix is the full state and the algorithm is complete. Otherwise let \(r_0=|y|+|z|\), the number of retained bits above the second deleted position. Two trajectories that have the same upper raw prefix \((y,a,z)\) keep this equality. Apply one letter to put both into their valid reconstructed image encodings, so all deleted positions obey the higher-prefix rule with the same clock offset.

Suppose the two trajectories at a common layer agree in their first \(k\) retained bits, where \(k\ge r_0\). To determine the first \(k+1\) retained output bits, one needs at most the first \(k+2\) raw input bits. This raw prefix includes both highest deleted positions, so it contains at most \(k\) retained bits. The deleted bits within it are determined by still higher retained bits and the common clock offset. Accordingly the whole raw prefix agrees, and after one letter the trajectories agree in at least the first \(k+1\) retained bits. Once all retained bits agree, their deleted bits agree by reconstruction, so the full states coincide.

For a suffix longer than \(s+1\) letters, compute the actual upper raw prefix at layer \(T-s-1\), fill the lower field arbitrarily, and simulate the last \(s+1\) letters. One step constructs an image encoding and the remaining \(s\) steps suffice to synchronize the two states. For shorter suffixes simulate the actual starting state throughout. This is valid for an arbitrary original raw starting state. Neither its initial deleted coordinates nor the arbitrary late lower initialization are assumed to be consistent before taking the indicated first letter.

All enumerated steps, binary searches, and fresh-high calls have a polynomial bit cost. The solver therefore removes the candidate length as an obstacle for any proposed repeated-packet construction whose only clock dependence is a bounded-degree output XOR offset.

## Mixed coefficients below two high offsets

The algorithm also applies if only the output prefix through the second changing pure-offset coordinate has the stipulated form \(C_{\mathrm{prefix}}(x)\oplus e_{\mathrm{prefix}}(t)\). Every output bit strictly below that prefix may have arbitrary mixed clock-state terms of joint degree at most two. The full letters still have to be ordered.

Delete exactly the first two changing pure-offset coordinates \(a,b\). Any pair of raw inputs with distinct images cannot have its highest output difference at \(a\) or \(b\): all state-dependent differences up to and including \(b\) are common across time, so a different clock value of the offending offset would reverse the order. Thus deletion leaves an ordered projection of every letter, including the lower rows with mixed coefficients. In each image the values of \(a,b\) are determined by higher retained coordinates and the preceding time, as before. The upper-prefix algorithm uses only rows above \(b\), so it is unchanged. For the lower part, the same rectangular dependence bound on each projected letter yields one retained bit of synchronization per step after the first reconstructed image. In particular, mixed clock-state coefficients below two such offsets cannot restore a hard trajectory.

The joint-degree-two subclass is already \(\mathsf P\)-complete for trajectory evaluation and for promised forced labels under deterministic logspace reductions. The [trace-free circuit reduction](simple-start-quadratic-circuits.md) uses one static quadratic transition, so its offset is zero. Its one-start forced-label version has full product rank exactly two. Thus the compiler above gives the matching upper bound for this model even when the offset dimension and physical width vary.

The Lean lemmas check that an offset cannot vary the highest differing bit of an ordered pair, and that the shift buffer forgets its initial word after one full buffer length while any exceptional emission reaches its head after exactly that delay. The full algorithm and its complexity are proved in text. [Lean](ClockOffsetOrder.lean) · [Axiom audit](clock-offset-order-audit.log)
