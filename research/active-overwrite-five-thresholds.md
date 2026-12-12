# Five threshold states suffice for the active overwrite regime

Consider the persistent register \((c,y)\) in numerical order, with one control bit \(c\), a \(w\)-bit word \(y\), and \(N=2^w\). At clock \(t\), let \(B(t)\) be affine in the binary address. The decoder shifts \(y\) left and appends the old fresh bit when the top bit of \(y\) equals \(B(t)\), preserving \(c\). Otherwise it writes \(c'=1-B(t)\) and \(y'=c(N-1)\). The next fresh bit is a quadratic clock polynomial. This is the active overwrite regime \(R=1-B\) from the fresh-low structure theorem. Exact endpoint evaluation and suffix-safe labels are in \(\Delta_4^{\mathsf P}\) at exponential width and horizon. [Structure theorem](active-fresh-low-structure.md)

## Inverse and run evaluation

Treat a threshold as an integer in \([0,2N]\). For \(z=cN+y\), \(0<y<N\), its pullback at consumed fresh bit \(a\) is
\[
cN+B\,N/2+\left\lfloor(y+1-a)/2\right\rfloor .
\]
For \(z=N\) it is instead \(BN+N/2\); zero and \(2N\) absorb. Indeed the active half within each control block gives the ordered values \(2v+a\). The inactive adjacent half supplies the same endpoint when no active input reaches the threshold. At the middle, the first control-one image comes from the \(c=0\) inactive upper half for \(B=0\), and the \(c=1\) active upper half for \(B=1\).

Use reverse chronological time. On any constant-\(B=b\) interval an interior payload can only hit the \(b\) endpoint. Let \(D\) be its distance to that endpoint: \(D=y\) for \(b=0\), \(D=N-y\) for \(b=1\). If \(f=\mathbf1[a=1-b]\), the interior distance recurrence is
\[
D'=\left\lfloor(D+1-f)/2\right\rfloor .
\]
A hit absorbs if the control half is \(b\); otherwise it reaches \(N\), and the next inverse letter in the same run puts it in half \(b\) at payload \(N/2\). There can be at most one such reset per constant run. After \(w\) payload steps any surviving distance is one, and the next favorable bit \(f=1\) hits the endpoint. Finding the first such bit uses bounded-degree tests on binary-prefix cubes. Thus an arbitrary constant run, or any clipped part of one, is evaluated in polynomial time from any initial threshold, even if it is exponentially long.

## Five canonical thresholds at a checkpoint

A long run has at least \(w\) letters. Put its checkpoint exactly \(w\) letters into the run, including those letters. Consider a complete long run preceded by a letter from the opposite \(B\) run. Every interior entering threshold is already in the half of its payload nearest that preceding sign, with equality at \(N/2\) allowed. This follows from the pullback formula, including when the preceding letter started from \(N\). Its initial distance to the new endpoint is therefore at least \(N/2\), and it cannot hit in fewer than \(w\) payload steps.

At the checkpoint an interior start has either just hit, giving the middle or one of the two constants, or its distance is one. A start at \(N\) first resets to half \(b\) with distance \(N/2\); after \(w-1\) further steps its distance is exactly one, since repeated rounded division of \(N/2=2^{w-1}\) cannot round those steps in either direction. Hence the following five thresholds cover every possible output at the checkpoint of a complete run of sign \(b\):
\[
(0,\ \nu_b,\ N,\ N+\nu_b,\ 2N),\qquad
\nu_0=1,\quad \nu_1=N-1 .
\]

The five values are distinct and already sorted, since \(w\ge1\). Some may never be reached. They are still legitimate thresholds, so no reachability assumption is needed to use these canonical coordinates.

## Short gaps and succinct macro letters

Between two consecutive long runs, every constant-\(B\) run has length less than \(w\). Such a gap permits at most one middle event, however long the gap itself is. Indeed after a midpoint reset the payload is \(N/2\), and fewer than \(w\) payload steps cannot hit an endpoint. At any later hit the last \(w\) values of \(B\) must all be the same, by the rounded-inverse formula for the shift/reset register. Such a full window cannot lie in the short gap. Starting at an arbitrary threshold, use that formula and its last-mismatch test up to the first hit. If the hit is a middle, consume its reset and use the same short-gap procedure for the rest, with no further hits. [Identity shift rounded inversion](identity-shift-rounded-inverse.md)

Use all reverse clock slots as a succinct timeline with possible macro updates only at the checkpoints. At the slot of a checkpoint, decode each of the five indices using the preceding checkpoint's sign. Process the remaining constant tail of that previous long run, the short gap, and the first \(w\) letters of the current run. The output lies among the current checkpoint's five thresholds: a complete noninitial run starts after an opposite-sign letter by maximality of runs, regardless of the decoded candidate. Encode using the increasing order of those five thresholds. This gives a total nondecreasing map on the five indices because threshold pullback is monotone and both codebooks are increasing. Its extreme indices are fixed. All other slots are identities on the current encoding.

The relevant long-run endpoints are accessible in polynomial time. For an affine nonconstant \(B\) let \(M=2^p\) for its least supported forward address bit \(p\). Among aligned blocks of length \(M\), equal adjacent macro signs can occur only across a join from odd to even block index. All complete run lengths are \(M\) or \(2M\). If \(w\le M\), find the nearest opposite sign by evaluating affine \(B\) on binary-prefix intervals. If \(M<w\le2M\), long runs are the double blocks. Equality across boundary \(i,i+1\) depends on the XOR of the macro coefficients through the first zero of \(i\), the ordinary carry partition; the nearest such odd index can be found by selecting the extremal index in each allowed residue class. If \(w>2M\), all complete runs are short. These tests work with forward numeric indices even when processing in reverse. Constant \(B\) is handled directly as one interval.

Process any clipped first and last maximal runs directly as constant intervals. In the remaining range, process the initial short gap and the prefix up to the first complete long-run checkpoint on the actual threshold. Decode after the final checkpoint to process the rest of its constant run and the final short gap. If there is no complete long run, the intervening range is a single short gap. The initial graph state supplies the fresh bit for its first forward transition, so treat that final inverse step explicitly. No assumption on signs outside the queried interval is needed.

The ordered-word rank bound on five states with rank at least two gives trajectory evaluation in \(\Delta_{5-2+1}^{\mathsf P}=\Delta_4^{\mathsf P}\). Here both extreme indices survive every macro. Decoding and all preprocessing are polynomial time. Binary search over terminal thresholds stays in the same oracle class, recovers the terminal state, and computes the suffix-safe label on safe graphs. [Ordered rank bounds](ordered-rank-upper.md)

The compression uses the same number of coordinates even when a trajectory reaches the middle exponentially many times. A periodic medium-run example has this behavior and preserves a distinction between two adjacent thresholds. [Repeated midpoint example](beta-zero-medium-many-renewals.md)

Lean checks the finite inverse tables and the rounded constant-run arithmetic. The checkpoint compression and complexity proof are in text. [Lean](ActiveOverwriteInverse.lean) · [Axiom audit](active-overwrite-inverse-audit.log)
