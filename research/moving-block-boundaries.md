# Moving block boundaries in ordered polynomial words

For an ordered map on the full numerical binary chain, an internal cut is **closed** if the output prefix through that cut depends only on the matching input prefix. An open cut is one that is not closed. A block partition is valid if all its block boundaries are closed. The finest valid partition uses every closed cut.

**Theorem.** Fix \(d\ge 2\) and \(k\ge 1\). Let the rows of an ordered word be explicit joint-degree-at-most-\(d\) polynomials over a field in the raw binary clock and state bits. Assume Boolean outputs and numerical order on the whole state cube at every legal clock. At each legal clock suppose some valid partition has block widths at most \(k\). Over an entire contiguous interval of legal clock addresses, the cuts closed at every clock give a common partition of bounded width. Set \(e=d-2\), \(B=2^k\), and
\[
 U=(k-1)2^{3e+4}B(B-1)^2 .
\]
There are at most \(U\) open cuts at a single clock and at most \((3\cdot 2^e-2)U\) cuts open anywhere in the interval. On one aligned clock cube the factor is \(2^e\), and on an initial or terminal interval of a cube it is \(2^{e+1}-1\). The common partition is found by coefficient comparison in time polynomial in the explicit input size. The partition need not be supplied. At degree at most one, all cuts are closed.

Consequently the common-partition [cubic endpoint theorem](block-triangular-odd-cubic-trajectories.md) over a fixed odd field and the [degree-below-characteristic theorem](junta-block-trajectories.md) apply to these words. Exact ordered interval endpoints, full rank one, and the canonical coherent suffix cut on safe words are computable in deterministic polynomial time in those regimes. The same applies to rows given as explicit truth tables on a bounded number of raw clock and state bits, by representing the tables over a fixed sufficiently large odd field. The partition reduction itself has no restriction on the characteristic and no fibre cap.

## An open cut requires a mixed state monomial

Fix a clock and suppose the cut after bit \(b\) is open. Choose the first output row \(i\le b\) that depends on a raw bit below the cut. All earlier rows are functions of the \(b\)-bit raw prefix. Suppose every monomial in row \(i\) that contains a lower bit is linear in the state. Toggling a lower bit with a nonzero coefficient changes the value of row \(i\) by the same nonzero amount above every raw prefix. Thus over every raw prefix that row attains both Boolean values. There are \(2^b>2^{i-1}\) raw prefixes, so two distinct ones have the same earlier output prefix. Choose suffixes giving row \(i\) value one on the earlier raw prefix and zero on the later one. This contradicts numerical order. Therefore some nonzero monomial in the first affected row has at least two state factors, one below the cut. Conversely, any such monomial in a row above the cut witnesses nonclosure by uniqueness of squarefree coefficients. This argument holds in all characteristics. [Lean capacity for a uniform difference](OrderedSuffixDifference.lean)

## Balanced parent fibres close internal cuts

Fix one letter and any valid partition of widths at most \(k\). A parent fibre at the start of a block consists of the raw prefixes with one prescribed output prefix through this block boundary. Let its size be \(c\), let \(M\) be the alphabet size of the block, and let \(m_y\), \(0\le y<M\), count the extensions with child output symbol \(y\). Since the partition is closed, the counts have sum \(Mc\). All \(Mc\) extensions are ordered first by the ordinal \(a\) of their raw prefix in the parent fibre, then by the raw block symbol \(z\).

If all \(m_y=c\), the child symbol at \((a,z)\) is \(\lfloor(aM+z)/c\rfloor\). If a cut leaves \(\ell\) low bits of the block below it, its output prefix within the block is
\[
 \left\lfloor\frac{\lfloor(aM+z)/c\rfloor}{2^\ell}\right\rfloor
 =
 \left\lfloor\frac{a(M/2^\ell)+\lfloor z/2^\ell\rfloor}{c}\right\rfloor .
\]
For a fixed parent raw prefix this depends only on the raw block bits above the cut. Thus an open local cut at any parent raw prefix witnesses an unbalanced split of that parent fibre. [Lean floor-prefix identity](MovingBlockBoundaries.lean)

For a fixed parent fibre, at most \(M-1\) raw prefixes have nonconstant local tables. The table minima and maxima occur in order, and the maxima do not exceed the next minima. Each nonconstant table has a distinct minimum below the largest local output symbol. This is the [active-prefix capacity lemma](OrderedBlockActivity.lean).

## A bounded potential charges every open block

For an open cut in a supplied block, fix a witnessing upper raw prefix. Closure at the block endpoints gives an ordered local map on the block alphabet. Apply the mixed-state argument to this local map. There is a coefficient of an own-block monomial of degree at least two containing a bit below the cut. Before fixing the upper prefix, that coefficient is a polynomial in the upper raw bits of degree at most \(e=d-2\). It is nonzero at the witnessing prefix. A nonzero squarefree polynomial of degree at most \(e\) is nonzero on at least a \(2^{-e}\) fraction of the binary cube. Fixing the variables outside an inclusion-maximal nonzero monomial preserves its coefficient and gives at least one nonzero value for every such fixing. At least a fraction \(\delta=2^{-e}\) of raw prefixes therefore has the open local cut.

Sample a uniform raw state and its prefix at the block's start. Conditional on its upper output prefix, the raw prefix is uniform within the parent fibre. For \(c>C:=2^{e+1}(B-1)\), the chance its local table is nonconstant is at most \((M-1)/c <\delta/2\). At least \(\delta/2\) of sampled raw prefixes therefore witness a local open cut in a parent with \(c\le C\). On each such parent the child counts are unbalanced.

Use the following functions on nonnegative reals, where the potential is only needed for positive fibre sizes:
\[
 g_C(x)=x^2-(x-C)_+^2,\qquad \Phi_C(x)=g_C(x)/x\quad(x>0).
\]
The function \(g_C\) is quadratic up to \(C\) and continues as its tangent line \(2Cx-C^2\) above \(C\). It satisfies \(g_C(0)=0\) and \(0\le\Phi_C(x)\le2C\). Its tangent at \(c\) is a lower bound with slope \(2\min(c,C)\). If \(c\le C\) and one child count \(m_y<c\), its gap above this tangent is \((m_y-c)^2\ge1\). An unbalanced split always contains such a child, even if that child has no raw preimage.

Write \(c'\) for the child fibre size seen by the sampled state. Using the size-biased child distribution and the mass identity, conditional expected drift is
\[
 \mathbb E[\Phi_C(c')\mid\text{parent}]-\Phi_C(c)
 =
 \frac{\sum_y g_C(m_y)-M g_C(c)}{Mc}.
\]
It is always nonnegative by the tangent inequality and is at least \(1/(BC)\) on every unbalanced parent with \(c\le C\). The zero-count children contribute \(g_C(0)=0\) and are included in the tangent inequality. Thus a block with even one open internal cut contributes at least \(\delta/(2BC)\) to unconditional expected drift. The expected potential is bounded by \(2C\) over the entire chain of prefixes. Telescoping bounds the number of open blocks by \(4BC^2/\delta\). Each has at most \(k-1\) open cuts, which gives \(U\). [Lean tangent and additive gap](MovingBlockBoundaries.lean)

## From a per-letter bound to a common partition

Write each output row in squarefree form, grouping monomials by their state part:
\[
 F_i(t,x)=\sum_{\alpha} c_{i,\alpha}(t)x^\alpha.
\]
The mixed-state lemma says that a cut after bit \(b\) is open at clock \(t\) precisely when some \(i\le b\) and some state monomial \(\alpha\) with at least two factors and a variable past \(b\) have \(c_{i,\alpha}(t)\ne0\). These coefficient polynomials have clock degree at most \(e=d-2\). In particular, at joint degree two, the set of open cuts is independent of the clock, as it is read from the pure state-quadratic terms.

For the global count, each cut open anywhere has one such witness coefficient nonzero at some legal clock. A clock measure of mass \(D\) under which every such nonzero polynomial has support mass at least one bounds the union by \(DU\), by summing over cut–clock pairs. On a whole cube, uniform mass \(2^e\) suffices. On more general clock intervals the following lemma supplies the desired measure. [Lean incidence bound](MovingBlockBoundaries.lean)

### A sharp support bound for clock intervals

For a nonempty initial or terminal interval of a binary cube, every degree-at-most-\(e\) polynomial nonzero on the interval has support of mass at least one under a single measure of total mass at most \(P_e=2^{e+1}-1\). For an arbitrary nonempty interval, total mass \(A_e=3\cdot2^e-2\) suffices. The measure depends on the interval and \(e\), independently of the polynomial.

For \(e=0\) put unit mass at one clock. For an initial interval, choose its largest full aligned cube, consisting of the first \(2^q\) clocks. The remainder, if nonempty, is an initial segment of the next group of \(2^q\) clocks. Put uniform mass \(2^e\) on the full cube. If the polynomial vanishes there, it has no degree-\(e\) monomial consisting entirely of the free lower \(q\) clock bits. Any such coefficient is unaffected by fixing higher bits, since the total degree is at most \(e\). The restriction on the other group has degree at most \(e-1\). Use the one-sided measure for that degree on the remainder. The total is at most \(2^e+P_{e-1}=P_e\). Complementing all bits proves the terminal case.

For an arbitrary interval choose its largest aligned cube size \(2^q\) and group addresses by their high prefix above the last \(q\) bits. There are one or two complete groups. Three consecutive complete groups would contain an aligned cube of size \(2^{q+1}\). There are at most two partial groups, one terminal and one initial. Put total mass \(2^e\) uniformly on the complete groups, split equally if there are two. Use the one-sided degree-\((e-1)\) measure on each partial group. If a monomial of degree \(e\) using only low bits has nonzero coefficient, it survives in every complete group and their joint support mass is at least \(2^e\cdot2^{-e}=1\). Otherwise every group's restricted degree is at most \(e-1\). If a restriction on a complete group is nonzero, the uniform mass there is at least \(2^{e-1}\), which suffices. If it is nonzero on a partial group, its measure suffices. The total is at most \(2^e+2P_{e-1}=A_e\).

This gives one common partition on the whole interval. To compute it, scan the explicit witness lists and test a coefficient for identically zero on the \(O(n+1)\) aligned cubes covering the legal interval of an \(n\)-bit clock. Keep all cuts for which the tests give simultaneous zero.

### Examples attaining the time factors

For any integer \(u\ge1\), use disjoint intervals of \(u\) consecutive spatial cuts, one for each cell of a clock partition. At clocks in a cell, copy the state prefix above its interval, apply the saturated shift \(Y\mapsto\min(2Y+1,2^{u+1}-1)\) to the corresponding \((u+1)\)-bit block, and set all lower output bits to zero. This map is ordered. Inside the chosen block all cuts are open, since each nonlast output row is the OR of the top block bit and its immediately following raw bit. Every other cut is closed. Selecting the cell by Boolean clock polynomials of degree at most \(e\) gives joint degree at most \(e+2\). Take successive open-cut intervals to make the finest common block width one larger than the total number of open cuts.

For a full clock cube, the \(2^e\) assignments to \(e\) clock bits give disjoint selectors of degree \(e\). For an initial interval, construct \(P_e\) disjoint Boolean selectors of degree at most \(e\) by induction, with one selector on a singleton for \(e=0\). Choose a full group of \(2^q\) clocks followed by a copy of the smaller initial interval. Take \(q\) large enough that the highest \(e\) of the \(q\) low bits are zero throughout the smaller interval. The \(2^e\) assignments to those bits partition the full group. Their indicator polynomials vanish on the smaller interval, except the all-zero indicator. Subtract the new high group bit from that indicator to cancel there. Multiply the smaller interval's selectors by the new high bit. These \(2^e+P_{e-1}\) functions partition the extended interval.

For an arbitrary interval, use a tail of group \(00\), all of group \(01\), and a prefix of group \(10\), with \(q\) low bits per group. The two partial groups are reflected and ordinary copies of the degree-\((e-1)\) initial interval. Make \(q\) large enough that the highest \(e\) low bits are all ones on the tail and all zero on the prefix. The two partial groups have affine indicators on the three legal high codes. On the central group use the \(2^e\) low-bit assignment indicators. Subtract the left group indicator from the all-ones cell and the right indicator from the all-zero cell. Multiply the reflected and ordinary smaller-interval selectors by the corresponding affine high indicators. The result partitions the legal interval into \(2^e+2P_{e-1}=A_e\) cells. The same construction with a constant selector covers \(e=0\).

These examples attain the three time factors when the per-letter cut bound is \(u\), with pointwise block width \(u+1\). For joint cubic degree and pointwise width two they give examples of common widths three on a full cube, four on a truncated initial cube, and five on an arbitrary interval. The arbitrary-interval and one-sided examples promise order and width on the legal clock addresses. The full-cube bound applies when all raw addresses satisfy the promises.

### A sharp allowance for exceptional clocks

On a full clock cube, the same count applies if only a fraction \(1-\varepsilon\) of letters have width at most \(k\), provided \(\varepsilon<2^{-e}\) and all letters remain ordered. Every globally open cut then has frequency at least \(2^{-e}-\varepsilon\) among all clocks that are both good and open at the cut. Summing gives union at most \(U/(2^{-e}-\varepsilon)\). At \(\varepsilon=2^{-e}\), select a saturated left shift using an indicator of one assignment to \(e\) clock bits, and use the identity at the other clocks. The exceptional letters open all internal cuts. Their common width can be arbitrarily large.

## Recognizing the per-letter width promise

This part works even without numerical order. The width bound \(k\) fails in a letter exactly when there is a run of \(k\) consecutive open cuts. Check each candidate run in an aligned legal clock cube. For each cut list the coefficient polynomials \(c_{i,\alpha}\) of all crossing state monomials, including the linear ones if order has not been promised. A clock opens every cut in the run if and only if one tuple choosing a polynomial per cut has a product nonzero at that clock. Enumerate the tuples since \(k\) is fixed, multiply and reduce on the Boolean cube using \(t_j^2=t_j\). A reduced product is nonzero if and only if it has a nonzero value somewhere on the cube. The products have degree bounded by \(k(d-1)\), so the entire width test is polynomial. [Lean witness-product criterion](MovingBlockBoundaries.lean)

Lean checks the uniform-suffix capacity, floor-prefix identity, bounded potential inequalities, strict drift numerator, incidence count and witness-product criterion. The ordered-table deductions, interval support measures and sharp examples are written proofs. [Potential audit](moving-block-boundaries-audit.log) · [Suffix audit](ordered-suffix-difference-audit.log)
