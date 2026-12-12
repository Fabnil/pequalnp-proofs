# Polynomial trajectories for ordered triangular cubic words over odd fields

Fix an odd prime \(p\). A binary-addressed word on the numerical chain of \(s\)-bit states is given by \(s\) explicit jointly cubic coordinate polynomials over \(\mathbb F_p\). At every legal clock the output is Boolean, the letter is nondecreasing on the full chain, and row \(j\) reads only the clock and raw state bits \(x_1,\ldots,x_j\) in decreasing significance. Exact trajectories on arbitrary intervals from supplied starting states are computable in deterministic polynomial time in the description length, the clock length and \(s\). Both the number of states and the horizon may be exponential. The theorem permits arbitrary letter fibres and product rank.

Rank-one testing follows by evaluating the least and greatest starts under the ordered product. For a safe instance with a polynomial-time terminal taboo test, the exact suffix endpoint gives a canonical coherent cut. Adjacent nodes have the same suffix endpoint. The claim holds over fixed finite extensions by reducing squarefree coefficients to the prime subfield on each complete legal binary cube. For a legal clock interval that is not a full cube, split the queried interval into aligned binary cubes and process them in order.

The main structural bound is a constant number of candidate pivots for the row-retention tests. It applies even when the last stateful derivative vanishes on entire lower cubes. [Earlier conditional trajectory theorem](low-codimension-retaining-cubic.md)

## Local order rules

Write \(A_j=F_j|_{x_j=1}-F_j|_{x_j=0}\) for the own-bit derivative of output row \(j\). It is a quadratic in the clock and the raw prefix through \(j-1\). As the higher outputs agree when \(x_j\) changes, order gives \(A_j\in\{0,1\}\). For \(A_j=1\), row \(j\) copies \(x_j\); for \(A_j=0\), it writes a bit determined by the higher input.

**Retaining-prefix injection.** At a fixed clock, the output prefix through \(j-1\) is injective on the raw prefixes with \(A_j=1\). Indeed, if two ordered retaining prefixes have the same higher output, comparing own bit one at the earlier prefix to own bit zero at the later prefix violates order. Fixing a raw prefix through \(b<j\) on which every extension to row \(j-1\) retains therefore forces identity on rows \(b+1,\ldots,j-1\). Their ordered injection takes place between equal-size binary blocks. [Lean retaining-prefix injection](OrderedRetainingBlock.lean)

**Nesting at fibre cap two.** If the induced map of a contiguous upper prefix has all fibres at most two, the same holds at every shorter prefix, by counting free lower extensions. Suppose that at some raw word row \(j\) in that prefix has \(A_j=0\). The two raw choices at row \(j\) then have the same output prefix. Their four children at row \(j+1\) map to two possible output children, each with capacity two. Order sends the first two raw children to one output child and the last two to the other, so \(A_{j+1}=0\) on both raw parents. Thus the derivatives are pointwise nested through the given cap-two prefix. This argument also applies to the prefix of an induced letter at a fixed higher raw input. [Lean four-child saturation](DeadProfileRescue.lean)

## Bound on the possible pivot positions

Choose \(h\) to be the greatest **first** index of any nonzero coefficient on \(x_v x_w\), \(v<w\), in **any** own derivative \(A_j\). If there is no such term, set \(h=0\). For \(h>0\), its witnessing pair \(x_h,x_w\) permits a retaining assignment for every fixing of the clock and all other raw bits through \(j-1\). A nonzero mixed coefficient survives that fixing, so the resulting two-bit Boolean function takes value one somewhere. For a fibre of the output prefix through \(h-1\), at least a quarter of all extensions of each raw prefix to row \(j-1\) are retaining. All retained extensions inject into the same output block, whose capacity is one full block of free suffix bits. Hence the prefix through \(h-1\) has fibre cap four, and the prefix through \(h\) has cap eight because extending one row can at most double the cap.

Fix a high context consisting of the clock and the raw input through \(h\). By the choice of \(h\), all own derivatives below it are affine functions of the lower raw state bits. Their lower slopes are affine forms in the high context. A Boolean affine function over an odd field is constant or one literal: two nonzero slopes would force value \(2\) or \(-1\) on the two-bit face at zero. Call a lower position a live pivot if some derivative is a literal of the bit at that position.

At each high context there are at most three distinct live pivots. If one exists, let \(b\) be the greatest and choose a row \(i>b\) whose derivative is a literal of \(x_b\).

1. The induced prefix after \(h\) through \(b-1\) has fibre cap two. For each of its raw inputs one can retain at row \(i\) by choosing \(x_b\), with every bit from \(b+1\) through \(i-1\) free. Retaining-prefix injection bounds every fibre by two. Consequently the own derivatives in this prefix are pointwise nested. Distinct literals of binary variables cannot be nested, so all nonconstant derivatives here use one common earlier pivot.
2. Row \(b\) can itself read one more earlier pivot in its derivative.
3. Below \(b\) all nonconstant derivatives use \(x_b\) itself. For \(b<j<i\), fix any raw prefix through \(b\) on the retaining half of \(A_i\). Retaining-prefix injection forces identity in that suffix before \(i\). Therefore \(A_j=1\) on the entire retaining half of \(A_i\); if nonconstant, its literal must equal \(A_i\). For \(j>i\), every \(A_j\) is independent of raw bits below \(b\), by maximality of \(b\). If \(A_j=1\) at a raw prefix through \(b\), injection forces the whole suffix before \(j\) to copy, including row \(i\). This gives \(A_j\le A_i\), so any nonconstant literal here must again equal \(A_i\).

If a position is live at any context, some affine lower slope at that position is a nonzero function. It has support at least one half of the high cube, by pairing along an input with nonzero coefficient, or because it is a nonzero constant. Averaging the count of live pivots and using the per-context bound of three gives **at most six possible pivot positions on the whole cube**. These positions are read directly from the coefficient lists. One therefore does not need a separate domain search when a slope vanishes.

## A constant-size state partition

Separate the at most six possible pivot positions into singletons. In every intervening gap consecutive own derivatives are pointwise nested on the *whole* joint cube. Fix a high context and let \(b\) be its greatest live pivot, or \(h\) if there is none.

- If the gap precedes \(b\), the induced prefix through \(b-1\) has cap two, hence nesting.
- If the gap follows \(b\), fix the raw prefix through \(b\). All later derivatives are independent of all later raw input bits. Whenever row \(j\) retains, retaining-prefix injection forces rows \(b+1,\ldots,j-1\) to copy. Therefore the derivatives are nested throughout this suffix.

The greatest live pivot is one of the separated positions, so these two cases exhaust the gaps. The successive differences \(A_j-A_{j+1}\) *inside each gap* are consequently disjoint Boolean quadratics on the full joint binary cube. Each nonzero one has support density at least \(1/4\), so there are at most four per gap. Split at these drops. We obtain at most seven times five constant-derivative components and six singleton pivots. The split positions and equality of the quadratic derivatives are determined by coefficient comparison.

Every nonsingleton component has one own derivative, independent of every raw bit in that component. If it equals one, the component copies. If it equals zero and the component precedes the current live \(b\), the component must be an insertion shift. Fix all raw bits above the component. Its first output bit is fixed because the first derivative is zero, leaving an output half-block for that component. The cap-two property of the prefix through its end forces every point of the half-block to occur twice, in order. Thus the component maps its input number \(X\) of width \(w\) to
\[
X\longmapsto \left\lfloor X/2\right\rfloor + 2^{w-1}F_{\rm head}(t,\text{higher raw input},0).
\]
If instead the component follows \(b\) and its derivative is zero, nesting after \(b\) makes **every row of the whole suffix from this component onward strict at that slot**. The strict writes in this case can depend on the actual clock and on any earlier raw bits.

Only a constant number of different own-derivative polynomials appear below \(h\). The affine coefficients of their at most six possible lower pivot bits determine \(b\) on each high context. Include the time parts of these explicit affine forms, and the clock observations for the component derivatives, singleton rows and arithmetic heads, in a common clock grammar. These rows are Boolean cubics or quadratics, so their state-uniform clock observations are extracted in polynomial time by the [constructive affine observation theorem](odd-prime-ordered-word-products.md#a-constructive-observation-lemma). A fixed number of affine clock observations generates polynomially many grammar nodes by prefix offsets. The upper cap-eight prefix is treated by the [compact radix annotation](compact-radix-trajectories.md), adding its constant number of necessary observations. Its annotated grammar carries the true raw upper input through \(h\) at each slot.

## Scheduling the strict suffix updates

Process the remaining components from highest to lowest, using the grammar of the actual already processed higher input. A singleton is annotated by its two-state transition table. On a long component the current \(b\) and its own derivative are determined from the grammar and known higher raw bits. Mark all slots where the component follows \(b\) and is strict. This mark needs no bit of the component. Each marked slot is strict on the entire currently unprocessed suffix.

If the unprocessed suffix has width \(w\), locate the last at most \(w\) marks using capped counts and rank selection in the grammar. If there are at least \(w\) marks, begin just before the earliest selected mark with an arbitrary unprocessed suffix. The higher raw state there is the full state in the annotated terminal found by rank selection, including the actual input of every previously processed component at that slot. These components have each been annotated on the current interval by their arithmetic or two-state tables. When a recursive interval begins after an earlier marked slot, its supplied higher state also includes the direct update at that slot. Two runs with the same actual upper trajectory preserve agreement of a common suffix prefix under every triangular update. Each marked slot increases that agreement by at least one. Thus the restarted run has the exact endpoint after the \(w\) marks. If there are fewer, start with the actual supplied suffix. [Lean simultaneous suffix forgetting](TriangularSuffixForgetting.lean)

Split that final interval at its marked slots. In each unmarked interval the current component copies or performs its one-bit insertion shift, so its actual trajectory can be annotated by the compact radix algorithm with divisors one and two. Recurse on the remaining components with that annotated grammar. At a marked single slot directly evaluate the full explicit letter at its actual numerical clock address, recovered from the position in the ordered interval. Pass the complete current state between calls. There are at most \(w+1\) recursive intervals per call, the component count is bounded independently of \(s\), and every grammar operation at one level is polynomial in the current grammar and decoder sizes. This yields the claimed uniform polynomial time. In particular the argument does not require a polynomial-size grammar for the full trajectory of a strict component through all of its resets.

## A dead-profile example where a reset does not propagate

Take raw state \((a,u_1,\ldots,u_w,b,z)\), \(w\ge2\), and a clock bit \(\tau\). Let
\[
a'=\tau,\qquad u_1'=a,\qquad u_j'=u_{j-1}\ (2\le j\le w),\qquad
b'=u_w+(1-a)(1-u_w)b,\qquad z'=abz .
\]
These rows are Boolean triangular cubics. The output \(u_1'\) separates the raw \(a\)-groups. For fixed \(a\), the outputs \(u_2',\ldots,u_w'\) preserve the raw prefix of \(u\) through row \(w-1\). The remaining output \((b',z')\) is ordered on the three raw bits \((u_w,b,z)\). At \(a=0\), the first branch \(u_w=0\) copies \(b\) and sets \(z'=0\), while \(u_w=1\) sets \((b',z')=(1,0)\). At \(a=1\), the output \(b'=u_w\) separates the two branches, and in either branch the new \(z\) is zero for \(b=0\) and equals the old \(z\) for \(b=1\).

The last stateful derivative is \(ab\), with an arbitrarily separated mixed pair. At \(a=0\) it vanishes entirely, and row \(b\) provides the actual pivot \(u_w\) through its derivative \(1-u_w\). Arbitrarily many consecutive \(\tau=0\) slots can strictly shift all \(u\) bits and still preserve different values of \(b\) when \(a=u=0\). Consequently strictness of an earlier component at an inactive last guard alone does not permit a suffix restart. The greatest live pivot places this component on the insertion side of the algorithm. If \(\tau\) is the leading clock bit and each half has at least \(w+3\) slots, the full product is rank one. The first half zeros out \(a,u,z\), and the second half fills \(a,u,b\) with ones while \(z\) stays zero. Each individual letter remains nonconstant.

## Recognizing the order promise

Testing order at every clock is coNP-complete even for Boolean triangular cubic decoders with full product rank one. Given a NAE-3SAT instance, let the raw clock encode its truth assignment. On the three literals \(u,v,w\) of clause \(j\) set
\[
C_j=1-u-v-w+uv+uw+vw.
\]
This is the Boolean quadratic indicator of all three literals being equal. Use the ordered output rows
\[
(0,\ x_1C_1(t),\ldots,x_1C_q(t),\ 1-x_1)
\]
for a \(q\)-clause instance. The letter is constant in each of the two \(x_1\)-halves. The prefix of clause rows compares their images in the correct direction when a violated clause exists. When all clauses satisfy NAE, the final row reverses the two images. Thus every letter is nondecreasing exactly when the NAE instance is unsatisfiable. A clock and two reversed states certify failure of order in polynomial time. Each letter has image size two, and after two slots the product is constant because the first row is always zero. An unused clock bit can ensure at least two slots. The point-evaluation theorem assumes order on the supplied decoder. [Schaefer's NAE-3SAT completeness theorem](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf#page=2)

Lean verifies four-child saturation at cap two, order of the finite lower table and of the resulting numerical map, and preservation of the two distinct dead-phase states. The structural pivot bound and the trajectory algorithm are written proofs using the cited compact radix and affine-observation results. [Lean](DeadProfileRescue.lean) · [Axiom audit](dead-profile-rescue-audit.log)
