# Polynomial macro-letter search for active overwrite

In the active fresh-low overwrite regime \(R=1-B\), let the persistent register be \((c,y)\) with one control bit \(c\) and \(s\) payload bits. The control clock \(B\) is affine in the binary address, and the fresh bit written at a layer is quadratic in the address. The exact suffix trajectory and suffix-safe cut are computable in \(\Delta_3^{\mathsf P}\), with exponential physical width and horizon allowed.

The five-threshold reduction uses checkpoints \(s\) letters into each complete long run of \(B\), reading backward, with canonical threshold menu
\[
(0,\nu_b,W,W+\nu_b,2W),\qquad W=2^s,\quad \nu_0=1,\quad \nu_1=W-1
\]
for the sign \(b\) of a long run. All non-checkpoint macro letters are identities and both extremes are fixed. We show that occurrence of a prescribed macro letter in an interval of this timeline is decidable in polynomial time. The first rank compression can then remove a state without an NP oracle, reducing to a polynomially evaluable four-state word of rank at least two. [Five-threshold reduction](active-overwrite-five-thresholds.md) · [Rank compression](ordered-rank-upper.md)

## Run parameters and interval ends

Let \(K\) be the weight of the least significant time bit used by the nonconstant affine function \(B\). A half is an aligned \(K\)-element interval of raw clock addresses. Complete maximal runs of \(B\) have one or two halves. A run is long when its length is at least \(s\). A constant \(B\), the scale \(2K<s\), and the scale \(K\ge16(s+2)\) already have polynomial-time algorithms, so we can assume \(s/2\le K<16(s+2)\). In particular \(K=O(s)\). [Long and short cases](beta-zero-long-short.md)

Throughout, an event is at the forward address \(s\) slots below its run's upper end, since this is the last slot consumed on reaching its backward checkpoint. Remove the supplied fresh-bit step at the original forward start before constructing macro events, so all raw old fresh bits in a macro are \(\tau(t-1)\). The first and last maximal runs can be handled directly even if they happen to be complete. The body uses only full runs with a neighboring sign at either end, both accessible within the query interval. For a proposed macro event validate that its two consecutive long runs are in this body and that its checkpoint is in the requested clock range. The initially decoded threshold, first complete long checkpoint, final run tail and boundary parts are handled as in the five-threshold reduction. Thus no wraparound of a clock index is used.

## Affine profiles in bounded neighborhoods

Write a raw clock address in two fields \((h,v)\). Suppose samples have a bounded number of high-field indices \(h=g+\ell\) for fixed bounded integers \(\ell\), and their fixed low-field values \(v\) range over constantly many neighborhoods of length \(O(K)\) near known offsets. Partition \(g\) by the simultaneous carry or borrow cases for these shifts. There are polynomially many cases, since each fixed bounded shift changes a fixed short low field and potentially propagates one carry or borrow through a suffix of the remaining bits. On a case all variable high coordinates appear in the same positions in all \(g+\ell\); bits changed by any shift are fixed on that case.

In a quadratic clock sample, the quadratic terms using only free coordinates of \(g\) are then the same at every sampled address. Call this common scalar \(Q_0(g)\). For a given shifted high field, the clock evaluation at low field \(v\) consists of \(Q_0(g)\), one affine function associated to that shift, a sum of low bits \(v_i\) times affine slope forms in \(g\), and a constant depending on the address pattern. The slope forms have the same variable coefficients for all shifts. Across a length-\(O(K)\) neighborhood, only \(O(\log K)\) least significant positions need vary: split the neighborhood at aligned blocks of length a suitable power of two, so higher positions are fixed on each of constantly many pieces. Each such fixed pattern adds one affine slope aggregate. Consequently all the local evaluations, even when there are \(O(K)\) of them, depend on the same scalar quadratic and \(O(\log K)\) affine forms. Adding constantly many affine control values preserves the bound. Enumerating the affine profile and quadratic bit takes polynomial time, and feasibility of the profile is an affine system and one quadratic equation. Interval restrictions on \(g\) can be split into polynomially many dyadic pieces.

## Case \(K\ge s\)

All complete runs are long. Use \(g\) as the lower half-index of the current run in forward address order. Guess the two adjacent run lengths, in \(\{K,2K\}\), and verify their signs and boundaries using \(B\) at bounded offsets from \(g\). In reverse order the macro starts just after the previous long checkpoint, processes its constant tail, and processes the first \(s\) slots of the current run. There is no short gap. The actual slot used by each lagged fresh bit lies within these aligned halves or an immediately preceding half. The offset list is bounded, and the simulation uses \(O(K)\) slots. Thus the affine profile above fixes the entire macro letter on all five input indices. Test for the prescribed type after simulating the macro.

## Case \(K<s\le2K\)

Write the sign at half-index \(u\) as \(u_0+C(\lfloor u/2\rfloor)\), where \(u_0\) is its low bit and \(C\) is affine. If \(C\) is constant there are no complete long runs. Otherwise let \(L\) be the weight of its least significant supported bit and put \(D(g)=C(gL)\). A complete long run starts at half-index \(2gL-1\) and includes half \(2gL\) precisely when \(D(g-1)\ne D(g)\). Successive such \(g\)'s are separated by \(\delta=1\) or \(2\), since \(D\) changes on every even-to-odd pair. Which case occurs is detected by the affine values at \(g-1,g,g+1,g+2\).

Put \(R=2KL\). In forward numerical addresses the current lower long run is \([gR-K,gR+K)\), and the preceding one in backward time is \([(g+\delta)R-K,(g+\delta)R+K)\). The short gap between them is
\[
 [A,G)=[gR+K,(g+\delta)R-K).
\]
Inside the gap \(B(t)\) is the bit of weight \(K\) plus the constant \(D(g)\). Every maximal short run in the gap has length \(K<s\) and begins after an opposite sign.

Process the tail of the preceding long run from its checkpoint on all five possible inputs. Each resulting nonconstant threshold is shared or has its lower payload in the endpoint half of the run just processed. The first short half has opposite sign, so a normal threshold starts with distance at least \(W/2\) from the new endpoint. It cannot hit that endpoint in fewer than \(s\) rounded steps. A shared threshold first renews to midpoint and also cannot hit inside the first short half. At subsequent flips the same distance bound applies to normal states because the preceding step gives a lower payload in its own endpoint half. Thus the short gap has no hits after its possible initial renewal.

If the gap has at most \(s+1\) slots, process it directly. Otherwise process the first \(s+1\) backward slots explicitly. There are now at least \(s\) ordinary rounded steps after any first-slot renewal. In the remainder the lower value is the word of the last \(s\) control bits plus the rounded-division carry. Its current carry can be read from the simulated threshold. At a later raw slot \(t\), the carry update compares \(a_t=\tau(t-1)\) with \(B(t+s)\). A discrepancy replaces the carry by its sign, while agreement preserves it. If there is any discrepancy in the deep gap, the last backward discrepancy gives a common carry for all surviving candidates. Otherwise each keeps its already computed carry. The control word at the end of the gap is determined by its phase and the last \(s\) addresses. [Rounded carry formula](identity-shift-rounded-inverse.md)

## Deep-gap test without expanding the gap

Use \(x=t-1\) as the variable ordinary fresh-clock address. After removing the first \(s+1\) backward slots the comparison interval is
\[
 [A-1,G-s-2).
\]
In it \(t+s=x+1+s\) lies inside the short gap. Consequently its expected bit is constant on each residue of \(x\) modulo \(2K\). The interval lies within the two (or one) aligned \(R\)-blocks indexed by \(g,\ldots,g+\delta-1\), after fixed boundary trims.

For each such block and each residue modulo \(2K\), the remaining within-block coordinates of \(x\) range over a fixed numerical interval. Partition that interval into binary-prefix blocks. The discrepancy \(\tau(x)\ne B(x+1+s)\) is quadratic in the remaining free coordinates once \(g\) is fixed. Its first nonzero in any one prefix block is supported on at most two free low bits, by the minimal-support lemma. Therefore the smallest discrepant \(x\), which is the last consumed backward, belongs to a polynomial-length enumeration of fixed within-block offsets. The enumeration depends on the block displacement, residue and fixed trims and does not depend on the unknown outer bits of \(g\). [Extremal-support argument](binary-quadratic-four-state-product.md#find-maximal-constant-runs-with-prescribed-endpoints)

Guess one of these offsets, or guess no discrepancy. For a chosen offset require a discrepancy there and agreement at every earlier numerical address of the deep gap. For no discrepancy require agreement everywhere. These agreement checks split each large-block/residue restriction into aligned prefix cubes and use samples of free Hamming weight at most two. In particular every tested address has fixed within-block offset, even though the number of its low positions can be large. All deep samples share the same \(Q_0(g)\) after the bounded-shift carry partition. Once its value is enumerated, every sample test is a linear equation in \(g\). The discrepancy sign at the chosen point is determined by its residue and the gap phase.

The local samples for both runs and the warm-up slots are in constantly many length-\(O(K)\) neighborhoods of the two large-block boundaries. This includes the lagged samples, which just extend a neighborhood by one. For them use the local affine profile above, with large-block index \(g\) instead of the \(K\)-half index. Deep samples can use many different higher low-offset bits without affecting the number of enumerated forms: their values are imposed by linear equations, not enumerated. The source menu, tail and warm state, final common or retained carries, and first \(s\) slots of the current run then determine the macro type. All branch counts and linear systems have polynomial size. Binary bounds on checkpoint addresses translate directly to bounds on \(g\) since the within-block checkpoint offset is fixed.

## Finish the upper bound

Search first, last or preceding nonidentity macro positions by interval queries over the finitely many ordered five-state macro types. This gives an ordinary polynomial-time decoder for the first compressed word on four states. Its rank is at least two since the original extreme thresholds are fixed, and rank lower bounds persist under the increasing-coordinate compression. The four-state rank-promised evaluator lies in \(\Delta_3^{\mathsf P}\). Backward threshold queries, boundary handling and binary search of the suffix endpoint preserve that bound.

The macro search and its complexity analysis are proved in text. The replay checks the carry and candidate-offset decomposition on variable long gaps, against direct inverse iteration including the preceding run tail and the next checkpoint. [Replay](check-macro-letter-search.py) · [Replay output](macro-letter-search-replay.log)
