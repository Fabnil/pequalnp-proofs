# Eight ordered states admit polynomial-time trajectories at joint degree two

Use the full numerical binary chain with at most three state bits. All physical maps are nondecreasing, and every output coordinate is a polynomial of joint degree at most two in state bits and binary clock bits over \(\mathbb F_2\). The horizon and queried interval are given in binary. Exact trajectory endpoints are uniformly computable in deterministic polynomial time in the explicit description length. A polynomial-time terminal taboo predicate gives the canonical suffix-safe cut on a safe graph.

## Reduce the independent overwrite core to four states

At sign \(e=B(t)\) the physical register is \((c,b,a)\). If \(b=e\), the output above the feedback bit is \((c,a)\), otherwise it is \((1-e,c)\). Split the valid query into aligned dyadic cubes. The [low-polar-rank compiler](low-polar-full-decoder.md) handles cubes where the pure quadratic feedback has bounded polar rank. On the other cubes, the [high-rank fibre lemma](high-rank-feedback-fibres.md) makes the feedback constant on the fibres of the upper output, since the profile has at most six affine forms.

The decoration then has form \(\kappa_t(c',b')=Q(t)+C c'+\lambda b'\) with fixed bits \(C,\lambda\) and one quadratic clock bit \(Q\). This is the [canonical coefficient calculation](independent-exact-polynomial.md#the-control-changes-either-all-template-bits-or-none) specialized to one input bit below the head. Equating the feedback at inactive inputs \((c,1-e,a)\) and active inputs \((1-e,e,c)\) supplies the two coefficient identities.

Execute the first physical letter. At step \(t=v+1\) the incoming \(a\) equals \(\kappa_v(c,b)\). Use \(e=B(v+1)\), \(j=Q(v)+\lambda e\). The reduced update on \(c,b\) has table
\[
  T_{0,j}=(j,2,2+(j\oplus C),3),\qquad
  T_{1,j}=(0,j,1,2+(j\oplus C)).
\]
The entries are numerical states and the additions by 2 are integer additions. Each letter has rank three. After each letter encode the state by its ordinal in that letter's image. The bridge for adjacent labels \((e,j),(f,k)\) is identity precisely when the second letter separates the first image. Its exact rule is as follows.

- If \(e=f\) and \(C=0\), identity requires \(j=k=e\).
- If \(e=f\) and \(C=1\), identity requires \(j=0,k=1\).
- If \(e\ne f\), identity fails exactly when \(j=k=1+(1+C)e\) over \(\mathbb F_2\).

Call a bridge at left source \(v\) marked if the identity test fails. In that case its width-three table has rank two. The local rank, order and identity tests are [checked in Lean](OverwriteFourOrdinals.lean).

## A bin without marked bridges determines its low clock

Consider an aligned source bin of at least eight points and assume all bridges with both sources in the bin are identities. Write \(v=2h+u\) and
\[
 Q(2h+u)=q(h)+u D(h),
\]
where \(D\) is affine. The case where \(B\) has least supported weight 2 is covered by the [exact original register length theorem](exact-queue-length-polynomial.md). We give the other cases.

If \(B\) is constant or its least supported weight is at least 4, take the even \(h\)'s. Then \(B(2h+1)=B(2h+2)\). Fix that sign on a nonempty affine coset of codimension at most two in \(h\). The same-sign bridge rule fixes both feedback bits and in particular \(q(h)\) on that coset.

For least supported weight 1 write \(B(2h)=A(h)\), \(B(2h+1)=1+A(h)\) with \(A\) affine. First suppose \(D(h)=\lambda\) is possible in the bin. Impose it on a nonempty coset where the carry of \(h\mapsto h+1\) is zero or one. The union of those carry cases contains three quarters of the \(h\)'s and intersects every nonempty affine level set of \(D\). Both \(h\) and \(h+1\) stay in the bin. On the chosen carry case fix the sign \(B(2h+1)\). This also fixes \(B(2h+2)\) because \(A(h+1)+A(h)\) is constant there. If the signs differ, \(D=\lambda\) makes the two adjusted clock bits equal, and the forbidden equal pair fixes their remaining bit. If the signs agree the same-sign rule fixes both bits or rejects the case. Thus \(q(h)\) is constant on an affine coset of codimension at most four.

If \(D(h)\equiv1+\lambda\), consider odd source bridges \(2h+1\to 2h+2\) with \(h,h+1\) inside the bin. Their signs are \(A(h+1),1+A(h+1)\). The forbidden condition becomes
\[
  q(h)=s(h),\qquad q(h+1)=s(h)+1,\qquad
  s(h)=\lambda+(1+C+\lambda) A(h+1).
\]
If \(1+C+\lambda=0\) the direction of the forbidden change is fixed. Otherwise \(C\ne D\). A same-sign even source bridge would require \(D=C\) by the table, so none is permitted. Therefore \(A(h)=A(h+1)\) throughout the bin and the direction is again fixed. In both cases \(q\) is numerically monotone. A monotone quadratic depends on at most its two highest bits. Its derivative in the lowest relevant bit can be nonzero at only one assignment of the higher bits by monotonicity, whereas a nonzero affine derivative over two or more higher bits has support at least two. Strip irrelevant low bits to establish the claim.

These facts give a reconstructible clock, stronger than a bound on polar rank alone. In the affine coset cases its direction and coset are known once the bounded affine data \(D\) and \(B\) at the bin origin are guessed. Constancy pins the mixed high–low slope of \(q\) on the direction subspace. Check that the fixed pure low polar form vanishes there, and impose affine equations in the unknown high bits by testing differences from a representative along a basis. Guess the at most four remaining slope coordinates and the value of the pure high quadratic. This determines the entire low \(q\), and \(D\) has just one high affine offset. In the monotone case enumerate the possible tables on the two highest bits and impose equality by comparing the constant, linear coefficients and fixed quadratic part. In either case the whole low \(Q\) is determined by a bounded number of guesses with affine equations and one quadratic equation on the high bin index. The polar rank of the pure low part is bounded: restriction to codimension at most four costs at most eight units of rank, and restoring \(u\) costs at most two. For bins shorter than eight points we can enumerate all feedback bits directly.

## Find the last two-ordinal collision

A fixed adjacent type can be searched in polynomial time in any binary range. Enumerate the carry cases for \(v+1,v+2\), so their bits are affine in the common free coordinates. Use affine equations for the signs and two quadratic evaluations for the \(Q\) bits. The two evaluations have the same pure quadratic part on these coordinates. Subtract one from the other. Binary search gives extremal positions. The same argument handles any fixed-length neighborhood.

For consecutive marked bridges \(s<t\), search over gap scales as in the [forced-rank-two product algorithm](quadratic-forced-rank-two-products.md#find-a-collapsing-pair-without-quantifying-over-an-oracle). If their distance is bounded, the local search suffices. Otherwise choose aligned bin size \(D_0\) with \(2D_0\le t-s-1<4D_0\). Guess the bounded displacement between their bins and the position of a whole reference bin inside the gap. Include the extra adjacent bin when needed to evaluate the bridge at an edge. Partition the variable common high bin index by the simultaneous carry cases for these bounded shifts. The pure low part of \(Q\) is common. Differences of the mixed high–low slopes between bins are fixed after the carry partition since the free high bits occupy the same positions.

Reconstruct the reference clock by the preceding section, fixing the low slope on every touched bin. Guess the bounded number of high \(Q\) values and affine sign offsets. They impose affine equations and have one common pure quadratic part in the high index. Now all low words are given by polynomial coefficients. The local carry search finds the last mark in the left bin, the first in the right bin, and checks absence of marks in the interior bins. For clipped edge bins split off the high-index boundary values so that all low bounds are fixed. Check the proposed gap and reference-bin bounds. This determines the endpoint tables, whether the later merges the earlier two-point image, and which ordinal it writes if it does. Test the high-index constraints by affine elimination and one quadratic test. Every consecutive pair appears by choosing its actual scale, reference bin, and clock data. The enumeration is polynomial in the binary address length.

Find the first mark using local search. Between consecutive marks all intervening bridges are identities. The pair either merges the two points or transports their increasing ordinals. Binary search on the later endpoint finds the last merging pair. Its written ordinal persists in all later two-point images. Without a merging pair use the actual ordinal at the first mark. Without marks the original three-point ordinal persists. Decode with the last image and restore the raw feedback bit using the preceding clock. Handle the first shortened letter directly.

## Complete the eight-state compiler

Use the [contiguous active-interval theorem](contiguous-active-block.md). An active row reads the next lower raw state bit. If there is no active row, apply the [triangular compiler](triangular-two-gap-compiler.md). When the closed core reaches the bottom, its invariant prefix is supplied and stays fixed. The identity quotient is covered at every scale. So is the absorbing overwrite quotient, where inactivity is permanent and the feedback then obeys a scalar affine recurrence. The independent overwrite quotient uses all three state bits and is the two-bit register case above. [Identity compiler](identity-feedback-all-scales.md) · [Absorbing overwrite](closed-active-core-compilers.md#constant-activity-sign-and-the-absorbing-control-regime)

On high-rank cubes the [canonical tail lift](canonical-core-tail-lifting.md) allows an arbitrary triangular tail below any of the solved cores. This includes a two-bit identity core, where the synchronized reset predicate is checked with a one-bit template. Low-polar-rank cubes already have an arbitrary-tail compiler. Thus the result holds with an arbitrary invariant prefix and triangular tail whenever the closed core has at most three non-invariant bits. The cube decomposition transfers the exact full state and requires no global polar-rank assumption.

## The remaining core problem

The uniform exact endpoint problem for all jointly quadratic ordered decoders is polynomial-time Turing-equivalent to its restriction to canonical high-polar-rank independent overwrite cores with at least three shift-register bits. The converse reduction is inclusion. In the forward direction, use the active-interval theorem to identify and pin the invariant prefix and split into aligned cubes. The triangular, low-rank, identity and absorbing overwrite cases are already polynomial. Only the independent overwrite core is queried in the remaining case. The canonical tail lift needs only polynomially many pointwise core endpoints and local quadratic tests, so it is valid as an oracle reduction. The compiler here handles the two-bit register, and the [excursion and long-packet results](overwrite-double-shortened-length.md) resolve two further ranges of the remaining core.

Lean checks the finite ordered tables and rank tests. The reconstruction of mark-free bins, last-collision search and combination are proved in text. [Axiom audit](overwrite-four-ordinals-audit.log)

## Sixteen states with an NP oracle

The same reduction gives an \(\mathsf{FP}^{\mathsf{NP}}\) algorithm for every four-bit ordered joint-quadratic decoder. The only new independent overwrite case has three register bits and one control. For \(M=1\) use the doubled-run excursion; for \(M\ge8\) use the long-packet argument; for constant mode use the constant-sign evaluator. The two remaining scales \(M=2,4\) satisfy a forced rank-three alternative for packets of eight and four letters, respectively. These are checked by the finite tables of the [sixteen-state packet theorem](medium-sixteen-packets.md), and the fixed-threshold hierarchy algorithm gives the NP-oracle bound. The tail reduction works with this oracle because its remaining operations are polynomial with a polynomial number of endpoint queries.
