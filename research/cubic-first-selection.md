# First qualifying candidate with two absorbing bands at cubic degree

There is a fixed 32-state ordered decoder of joint Boolean degree at most three that scans candidates with a coNP qualifier and commits to the Boolean label of the **first** qualifying candidate. The two committed bands are permanent. Their final raw states can be normalized to 6 and 28. In particular, exact endpoint evaluation is \(\Delta_3^{\mathsf P}\)-hard under the promise that the complete product has rank exactly two and sends every raw state to 6 or 28.

This supplies a first-winner operator at the same joint degree as the [sixteen-state last-write endpoint](cubic-second-level.md). The additional feature is that a previously committed answer survives either later polarity, on both sides of the pending interval.

## The letter

Write the five state bits as \((H,G,A,B,C)\), in decreasing significance. Let \(q=2H+G\) be the high band. Bands 0 and 3 represent permanent outputs zero and one. Bands 1 and 2 are pending aliases. Let \(s\) be the direction bit and \(\gamma\) the latch bit. The scan sign \(e\) is affine in the physical clock. The fresh bottom bit \(j\) contains the same pure cubic witness challenge as in the eight-state scan. All displayed gate formulas are over \(\mathbb F_2\). Put

\[
\begin{aligned}
P &= AB+e(A+B), & R &= AC+e(A+C),\\
M &= HG+A(H+G), & K &= 1+G+s+\gamma .
\end{aligned}
\]

The new bits are

\[
\begin{aligned}
H' &= (1+\gamma)(HG+(1+s)(H+G))+\gamma H,\\
G' &= (1+\gamma)(HG+s(H+G))+\gamma M,\\
A' &= KP+s(1+G+\gamma),\\
B' &= KR+s(1+G)+\gamma(1+M+e(1+H+s)+Hs),\\
C' &= j.
\end{aligned}
\]

These have joint degree at most three when \(s,e,\gamma\) are affine slots. There is no multiplier on the cubic fresh bit. Lean verifies numerical order for every independent setting of \(s,e,\gamma,j\) and all 32 raw state inputs. [Lean](CubicFirstSelection.lean) · [Axiom audit](first-selection-audit.log)

When \(\gamma=0\), an up scan \((s=0)\) normalizes both pending bands to 2, and a down scan normalizes both to 1. On the selected pending band the low bits perform exactly the original eight-state letter. On the other pending band the leading scratch pair is constant 00 in the up scan and 11 in the down scan. This clamping orders the merged bands. The two extreme bands remain in their respective high bands.

When \(\gamma=1\), the high output is \((H,M)\). Band 1 sends its low-\(A\) part to 0 and keeps its high-\(A\) part at 1. Band 2 keeps its low-\(A\) part at 2 and sends its high-\(A\) part to 3. An ordinary inner scan gives \(A=0\) precisely when no counterexample exists, and its reflection gives \(A=1\) in that case. Thus a passing candidate commits to 0 for \(s=1\), and to 3 for \(s=0\). A failing candidate stays in the selected pending band with \(A'=s,B'=1+s\). Its next latch sees the same rejecting top scratch bit.

## Honest selection with a changing direction

Use the local preparation, test, latch and exit packets of the [eight-state existential decoder](pure-cubic-eight.md), in its ordinary orientation for \(s=1\) and reflected orientation for \(s=0\). The ordinary scan searches for a counterexample and a valid gate trace. The first scan letter has \((e,j)=(1+s,s)\), because its challenge is zero. When a new direction finds the other pending band, this first letter moves it to the selected pending band with scratch 0 for the up scan and 7 for the down scan. These are the first-letter outputs from the already-counterexample rails themselves. From that point the remaining letters behave exactly as an inner scan that had already found a counterexample. The resulting false negative is harmless. Duplicate each candidate on an ignored binary clock coordinate. The first copy either commits correctly or restores the selected pending band. The second copy starts from its neutral scratch 3 or 4, so it tests the row exactly. A terminal latch at the end of each copy uses final bit \(j=1+s\).

This yields the first qualifying label on a single trajectory. The same rule applies to any raw initial scratch in a pending band. From the complete eight-state product table, an arbitrary scratch input can falsely reject a qualifying first copy but cannot falsely accept a failing row. Rejection restores a neutral scratch, and the second copy evaluates it exactly. The Lean statement `select_first` applies to arbitrary lists of doubled blocks, starting with arbitrary pending scratch. Each block supplies the low-scan facts on neutral, already-counterexample, and arbitrary entries. The verification of the first-winner operator is independent of the Boolean verifier compilation. [Existing eight-state scan proof](PureCubicEight.lean)

## Binary address and exact rank promise

For a row with logical label \(b\), put \(s=1+b\). The label is one staged clock bit, and can be the output bit of a guessed oracle transcript. Complement the candidate-address field to scan rows in reverse lexicographic order. The first passing candidate then has the lexicographically largest feasible transcript. As in the [prior transcript reduction](cubic-second-level.md#lexicographic-endpoints), the residual verifier is coNP and the all-negative transcript can be extended to a feasible row. Every positive claim about a \(\Sigma_2^{\mathsf P}\) query comes with an existential witness and passes its remaining universal verification. Thus the endpoint answers a \(\Delta_3^{\mathsf P}\)-complete problem. The upper bound on this verifier-indexed family finds the first qualifying row using \(\Sigma_2^{\mathsf P}\) prefix-existence queries.

The layout adds one ignored duplication bit immediately behind the row field, before the scan/latch bit. A leading bit \(Z\) appends an entire normalization region with all rows failing. In the original trace verifier the final equation requires counterexample output \(W=1\). Replace it by the quadratic equation \((1+Z)(1+W)=0\). With \(Z=1\), any correct trace witnesses a bad inner row, so no pending state commits in the normalization region. Arrange the row order so the final row's label is zero, and hence its direction is down. This is automatic when the logical row field is the complement of the raw counter: the final logical output-bit coordinate is zero.

On the committed low band, all letters of a down latch act as the ordinary eight-state scanner. In the final normalization row the latch covers the full inner-clock word and has a valid counterexample, so it sends that band to raw state 6. On the committed high band, the final down latch at \((e,j)=(1,0)\) sends every scratch value to 4, giving raw state 28. Both normalizations preserve the corresponding high band. Both bands have representatives in the raw image throughout. If some genuine row qualifies, one of the two committed bands is reached from every pending input by the end of its double copy, and the final product has precisely the two raw images 6 and 28. The feasibility of at least one row is guaranteed by the oracle transcript construction. `down_latch_on_low_band` and `down_latch_finishes_high_band` check the local normalization equalities. The rank guarantee follows by combining them with the full eight-state pass table.

## An obstruction to a single reset sector

The high band is pending exactly when the parity of its two bits is one. On a fixed pending input band, the mixed derivative of base output parity in the pair \((A,\gamma)\) is one. The scan gives parity one, and the latch gives \(H+A\). On fixed input band zero the same derivative is zero, since the two output bits are fixed at zero.

Suppose one sector of extra clock coordinates must implement the old decoder on its complete old state and clock cube. Fixing another value of those extra coordinates changes each output by a polynomial of degree at most two in the old variables. Indeed every surviving difference term in the joint ANF originally contains at least one extra coordinate. The \((A,\gamma)\) mixed derivative of any such correction is a constant independent of the input high band. If the new sector keeps band zero fixed at every old address, the correction must have derivative zero there and hence also on every pending band. Consequently even one pending band cannot remain within the two pending aliases throughout all values of \((A,\gamma)\) in that sector. This argument does not require numerical order or any behavior on band three.

The constraint only excludes a reset sector that keeps the tested pending band within the two pending aliases on every old clock and scratch configuration. A multi-letter bridge can use additional intermediate bands or exploit correlated clock addresses. A fixed-address forced cut still needs such a bridge or another replay mechanism. The construction above gives a first-winner endpoint and an exact rank-two promise.
