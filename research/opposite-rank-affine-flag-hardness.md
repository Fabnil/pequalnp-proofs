# Hardness with a common three-point image and complementary ranks

The [five-state affine-flag scanner](affine-flag-three-colourability.md) can be modified to isolate which parts of the width-32 argument are essential. Exact endpoint evaluation is NP-hard for one affine flag, three ordinary affine profile bits and one scalar quadratic. On six ordered states there is a common set \(I=\{0,2,4\}\) with the following properties.

- Off the affine flag every letter has image exactly \(I\).
- On the flag, the quadratic-zero letter has image \(I\) plus one point, and its quadratic-one alternative has image \(\{0,4\}\).
- At every realized flagged affine profile both quadratic colours occur.

These properties hold for the entire scanning word, including the candidate resets. The high-rank letters of the actual word occur on one affine carrier. Thus the combination of a common three-point image, one affine carrier and complementary rank four versus two leaves a hard endpoint problem when the carrier dimension and codimension can grow.

## Factoring the colour through the flag

Use the affine pairs \((\ell_j(a),m_j(a))\) and the main fields \((a,g,x,z,h,y)\) of the original construction. Adjoin one leading binary bit \(w\), so the \(w=0\) pass over all assignments precedes the \(w=1\) pass. Use the affine flag
\[
 U=\{g=1,\ h=0,\ x_i+m_i(a)+y_i=0\text{ for all }i\}.
\]
Give the clock the scalar quadratic
\[
 Q=w+\sum_i(\ell_i(a)+\ell_{i-1}(a))(x_i+m_i(a)+y_i),\qquad \ell_{-1}=0 .
\]
It equals \(w\) on \(U\). The affine profile is \((g,h,z)\). Flipping \(w\) leaves this profile and the flag unchanged while complementing \(Q\). At a flagged nonsentinel source in the \(w=0\) pass, its \(h=0\) receiver has colour \(\ell_j(a)\) where \(j\) is the first zero of \(y\). This follows because the increment flips precisely the \(y_i\) for \(i\le j\), and their coefficients telescope.

## Letter tables and rank

On states \(0<1<2<3<4<5\), permanently accept at 0. State 2 is live, 3 remembers a bad-edge candidate, 1 remembers a possible sentinel, and 4 is failed. State 5 is used only to make the reset surjective onto \(I\). The following tables give outputs on states \(0,\ldots,5\) in order.

| Clock condition | Table |
| --- | --- |
| \(g=0\) | \(022224\) |
| \(g=1,h=1\) | \(002244\) |
| \(g=1,h=0,\ U=0,\ Q=0\) | \(022444\) |
| \(g=1,h=0,\ U=0,\ Q=1\) | \(022244\) |
| \(U=1,\ Q=0,\ z=0\) | \(023444\) |
| \(U=1,\ Q=0,\ z=1\) | \(011244\) |
| \(U=1,\ Q=1\) | \(044444\) |

They are all nondecreasing. For profiles with \(g=0\) or \(h=1\), the flag is always false and the listed map works for either colour. The images of the rows give the stated rank properties. Actual rank four is equivalent to \(U=1,w=0\).

## Correctness of the two passes

Every flagged \(h=0\) slot has a nonflagged immediate predecessor. Inside the same \(x\)-field, a \(y\)-increment changes \(y\), and for a fixed \(x\) only one \(y\) satisfies the flag. If \(y=0\), the predecessor is either in the resetting phase, in an \(h=1\) segment, or in the previous assignment. Thus from the supplied start 2 every flagged input is in \(I\). In the \(w=0\) pass a flagged slot with \(z=0\) writes 3 on the live input. Its \(h=0\) receiver fails exactly if \(Q=0\), which is exactly \(\ell_j(a)=0\). The receiver is unflagged by the same uniqueness argument. A \(z=0\) sentinel rolls over to \(h=1\), where it clears without accepting. A flagged slot with \(z=1\) instead writes 1. Its receiver accepts exactly if \(h=1\), which is exactly the sentinel situation.

The two \(z\) sections are ordered below the \(x\)-field. Thus a bad edge with \(x<E(a)=m(a)+1^k\) occurs before both sentinel copies. The ordering proof from the original scanner says that such an edge exists exactly when \(\ell_j(a)=m_j(a)=0\) for some \(j\). Consequently the first pass accepts exactly when some assignment meets all affine-pair tests, and otherwise ends at 4.

In the \(w=1\) pass, every flagged letter has colour one. It sends every nonaccepted input to 4 without writing either buffer. No other letters can create the sentinel buffer 1. Each assignment block contains flagged slots, so the final result of this pass is still 0 if the previous pass accepted and 4 otherwise.

The clock uses \(\lvert a\rvert+2k+4\) bits and a polynomial-size coefficient list. A deterministic polynomial endpoint algorithm under the displayed structural promises would give a polynomial algorithm for three-colourability.

## Forced probes with both colours on the carrier

The safe wrapper of the [original scanner](affine-flag-three-colourability.md#a-safe-forced-query) also applies here. Reflect the logical states \(0,\ldots,4\) in the second scan and send the unused state 5 to the reflected map's value at 4. This preserves order and the cardinality of every image. The router and terminal padding use fixed lower-rank tables. Restrict the affine flag to the two scanning stages, where the low phase bit is zero. The new flag is still one affine subspace. On it both colours are still realized and the opposite rank bound still holds. The scanner portions have the stated common image property, with the same set \(I\) under reflection. The resulting safe graph forces the three-colourability answer at a supplied fixed probe.

[Lean](OppositeFlagScanner.lean) checks the map order and exact images. [Lean cutoff inequality](ReversedFlagCutoff.lean) checks the reversed significance comparison at all widths. The reduction and the safe wrapper are textual. [Replay](opposite-low-variant-replay.log) · [Code](check-opposite-low-variant.py)
