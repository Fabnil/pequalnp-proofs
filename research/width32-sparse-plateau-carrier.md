# Exact evaluation with few dyadic intervals of affine exceptions

Use the [canonical width-32 independent-overwrite core](symbolic-plateau-carrier.md) with fixed \(C,\lambda\) and arbitrary jointly quadratic feedback clock \(J\). Let the least supported sign bit have weight two and the next supported bit weight \(R=2^k\ge16\). The phase is strictly alternating within each aligned \(R\)-plateau. The binary horizon, the interval endpoints and the initial raw state are supplied. Size \(N\) counts the explicit polynomial coefficients and binary addresses.

The [plateau table theorem](symbolic-plateau-carrier.md) forms one affine guard \(U\) in the plateau index. On the two halves of an aligned \(2R\)-packet substitute high addresses \((G,0)\) and \((G,1)\). Let \(U_0,U_1\) be the resulting affine cosets in the packet index \(G\). If either is nonempty, let \(D\) be their common direction and \(b\) the number of free low coordinate axes in it, namely the largest \(b\) for which \(D\) contains the axes of weights \(1,2,\ldots,2^{b-1}\). Define
\[
  M = \sum_{i:U_i\ne\varnothing} 2^{\dim D-b}.
\]
Then exact endpoints are computable in deterministic time \((M+1)\operatorname{poly}(N)\), for any mixed rank or pure high polar rank. In particular, the evaluator is polynomial for \(\dim D-b=O(\log N)\) and whenever both flags are empty.

## Proof

Both flags and a constant affine profile, together with one quadratic bit of \(G\), determine the complete \(2R\)-packet map. Every fixed low sample in the two halves is the common pure quadratic on \(G\) plus an affine function of \(G\). The masked slope equalities that define \(U_i\) are independent of the quadratic bit.

Each \(U_i\) is a union of aligned intervals of size \(2^b\), because its membership is independent of the bottom \(b\) coordinates. The projected affine coset on the remaining coordinates has \(2^{\dim D-b}\) elements. List those elements by Gaussian elimination and enumerate the intervals. The two nonempty cosets are identical or disjoint. Merge identical intervals and sort. The query meets at most \(M\) flagged intervals and \(M+1\) unflagged gaps, with both flag values fixed on each piece.

On an unflagged piece the second plateau has rank at most three, so the packet does too. Apply the [rank-three constant-profile compiler](constant-profile-quadratic-bridges.md). On a flagged piece with fixed flags use the [opposite low-rank alternative compiler](opposite-low-rank-alternative.md). Its promise comes from the central run of signs \(e^2f^4e^2\) between the two halves. If a packet variant has rank four, its complementary scalar variant has rank at most two by the [central double bound](width-thirty-two-central-double.md). The table formula continues to be correct when the scalar colour is flipped artificially: this adds one to every feedback sample and leaves the two affine slope guards and the phase unchanged. Thus the promise holds for both table alternatives at every realizable affine profile in a piece. Affine profiles that cannot occur with those flags can be filled by a constant map. Their feasibility is an affine system, with at most two negated affine memberships. For each negated membership choose a violated row and test by Gaussian elimination. This checks realizability without inspecting the scalar quadratic.

For clipped packets at the physical endpoints of the original query, use the [strict short-run evaluation](variable-short-active-core.md) on the at most two clipped plateaus. Feed the exact raw state from each piece into the next. All horizon bounds are binary. The algorithm processes descriptions and interval products, with no table indexed by all raw clock addresses.

There is also a polynomial bound when \(U\) has constant codimension. Adjoin its independent affine row values to the existing profile. The two half substitutions preserve the linear parts of these rows on \(G\), so one common basis suffices for both flags. The opposite low-rank alternative compiler then applies to the entire packet sequence. Codimension \(O(\log N)\) gives its quasipolynomial bound.

## New families

Let \(R=4\cdot2^m\) and write \(t=RH+4v+r\), with \(m\) coarse offset bits in \(v\) and two residue bits in \(r\). Write \(H=(G,h_0)\), with \(n\) packet bits \(G\), and take \(B(t)=h_0+r_1\). There is a real double at every plateau boundary. For \(n\ge m\ge3\) put
\[
 J(t)=q(G)+\sum_{i=0}^{m-1}G_{n-m+i}v_i .
\]
The mixed rank is \(m\). The pure high quadratic \(q\) is arbitrary. The carriers in packet coordinates are both \(G_{n-m}=\cdots=G_{n-1}=0\), an aligned interval of size \(2^{n-m}\). In this family \(M\le2\), including when both \(m\) and \(n-m\) grow linearly in the address length. With \(C=1\) and \(\lambda=(0,1,0)\), one of the two ideal controls on a flagged plateau stays active for the whole plateau. The earlier fixed mixed-rank theorem did not supply a polynomial bound for this family.

For a second family add a pure quadratic term \(v_0v_1\) and remove all couplings between the residue and coarse offset fields. For \(m\ge3\) there is then a fixed quadratic monomial below the trim, so the plateaus have no affine exceptions. The mixed matrix between \(G\) and \(v\) is now completely arbitrary. For arbitrary safe graphs built from either family, exact suffix evaluation gives a canonical coherent cut by testing whether the suffix endpoint avoids the forbidden set. This has a uniform polynomial-time evaluator when membership in the terminal forbidden set does. For a shared graph and binary probe inputs this evaluator compiles into polynomial-size Boolean circuits.

## An ideal trajectory cannot cross a genuine double

Let a path stay active throughout one full strict plateau of length \(R\ge32\), with phase \(e\). On its first \(R-4\) letters its feedback must agree with the affine periodic ideal template, since those emitted bits are still tested inside the plateau. A nonzero quadratic on the plateau cube has support at least \(R/4>4\). Therefore its feedback agrees with the template even on the remaining four letters. At the next layer its ideal queue is \((e,e,1-e,1-e)\).

If the next phase is \(1-e\), the first new head test fails. Old control \(e\) joins fixed control \(e\). Old control \(1-e\) resets to control \(e\) with uniform \(1-e\) upper queue. After the second slot the leading queue bit still equals \(1-e\), so the first sign-\(e\) slot resets it to the toggling track. The [three-step Lean lemma](CentralDoubleFacts.lean) checks the exact resulting upper states for arbitrary feedback bits. Thus an ideal ending survives only within a constant-phase region, though a fresh ideal can enter after a double from a canonical track.

[Lean](QuadraticFirstSupport.lean) also checks the quadratic subevaluation lemma and its first-address consequence. The aligned cover, the degree argument for the ideal queue, and the trajectory and cut algorithms are textual. The clock description is an address function. The [result of Jeż](https://arxiv.org/abs/1110.2318) works with a straight-line program for the explicit word, which is a different input representation.
