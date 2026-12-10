# Polynomial ordered products when the unmarked action is unique

Let \(F_t\) be nondecreasing self-maps of one ordered chain under a binary clock, determined by \(O(\log N)\) affine profile bits and one quadratic bit. Every realized map is evaluable and has a listable image in polynomial time. Suppose that within every affine profile the realized maps of rank greater than two are all equal. Then exact interval and suffix products on a given input state can be evaluated in uniform polynomial time, even when the horizon and physical width are exponential. This weakens the [earlier assumption](quadratic-forced-rank-two-products.md) that at most one *quadratic value* gives a high-rank map.

In particular, arbitrary lists of paired ordered maps on three physical states admit uniform polynomial-time evaluation in this clock model, since every rank-three map on a chain of three points is the identity. No joint degree bound for the full state/clock map is needed. The result also applies after restricting to a common invariant three-point image set or passing to an ordered quotient on three states with a well-defined induced map.

Call letters of rank one or two marked. Call a profile active if a realized mark has that profile. A gap between consecutive marks contains only unmarked actions, so its product is determined by the affine profile word. The only missing step is a polynomial-time existence test for consecutive marked pairs with arbitrary binary endpoint bounds and a polynomial-time condition on the transport between their images. The former full-bin argument may fail if every profile in the interior is inactive. The following version also handles clipped edge bins without an active interior profile.

## Enumerate the endpoints

For a proposed pair \(s<t\), gaps of length zero or one are checked by enumerating the bounded displacement and its carry cases. For a larger gap choose a dyadic bin size \(D\) with \(2D\le t-s-1<4D\), and enumerate the displacement of the at most five bins met by the two marks and their gap. As in the earlier gap proof, keep the first high bin index \(H\) variable. Split into a polynomial number of simultaneous carry cases in which all bin addresses copy the same free high bits. Within any bin \(\delta\) write the profile and quadratic value at low address \(u\) as
\[
L_\delta(H,u)=\ell_\delta(H)+L_0(u),\qquad
Q_\delta(H,u)=q_\delta(H)+C_\delta(H)\cdot u+Q_0(u).
\]
Here \(L_0\) and \(Q_0\) are fixed, \(C_\delta-C_0\) is constant on the carry case, \(\ell_\delta,C_\delta\) are affine in the remaining high variables, and \(q_\delta\) is quadratic in them. Enumerate the high profile offsets and the constantly many values \(q_\delta(H)\).

For each realized low profile fibre in any bin, use the same lowest-pivot row reduction of \(L_0\) to parametrize its addresses by
\[
u=a_{\delta,\ell}+Bz .
\]
The free bits \(z\) have their inherited numeric order. Any pivot depends only on free bits above it, so the parametrization preserves increasing order within the fibre. The matrix \(B\) is independent of the bin and profile; only the offset differs.

The left mark is the last mark in its bin. The right mark is the first in its bin. For each possible marked profile and each marked quadratic value, the first or last matching point on the corresponding full fibre has at most two ones or zeros, respectively, in its \(z\) coordinates. To see this for the first point, restrict all its zero coordinates to zero; a degree-two polynomial nonzero at that point is nonzero at a support of size at most two, by multilinear interpolation. If this support were smaller than the given support, its point would be earlier. Complement all free bits for the last-point argument. This gives polynomial lists of candidate raw low offsets independent of the unknown mixed coefficients. An endpoint outside the permitted query is rejected. Points outside the query cannot interfere with the last-mark test after a valid left endpoint or the first-mark test before a valid right endpoint, since these tests only examine the actual gap.

## Verify none of the active fibres contains an intermediate mark

Fix two enumerated endpoints and the carry data. In each bin and active profile, the open gap cuts out a numeric prefix, suffix or the full cube in that fibre's \(z\) coordinates. Compute its length by binary search on the increasing parametrization. Empty fragments have no constraints. Reject a nonempty fragment in a profile with no realized unmarked alternative, since the whole fragment would be marked. On each remaining fragment there is a unique allowable unmarked quadratic value: an active profile has a marked value, so among the two values at most one is unmarked.

If all active fragments are empty, there is no restriction on intermediate quadratic values. Otherwise let \(T\) be the largest length among all active fragments, let \(j=\lfloor\log_2 T\rfloor\), and choose one largest fragment. Its beginning or ending aligned subcube of length \(2^j\) has the lowest \(j\) free coordinates of \(z\) unrestricted. Pick the appropriate extremal subcube for a prefix or suffix, and use the whole cube when it is the full fibre. The mark-free requirement makes \(Q\) constant with the required value on that subcube. Its pure low polar part must vanish there. Subtracting its value at the cube origin from its values on the \(j\) free basis vectors then pins the \(j\) coefficients \(C_0(H)\cdot B_i\) by affine equations. The fixed differences \(C_\delta-C_0\) give the corresponding known coefficients in every bin.

Every other prefix or suffix fragment has length at most \(T<2^{j+1}\). All its free coordinates above \(j\) are fixed. Split each fragment into at most two pieces at the value of coordinate \(j\), where that coordinate exists. In each piece all coordinates above the lowest \(j\) are fixed. After substituting the pinned coefficients, \(Q\) as a function of those lowest coordinates is a known quadratic polynomial plus an unknown constant offset \(q_\delta(H)+C_\delta(H)\cdot u_0\) at a fixed affine origin \(u_0\). Check that the known polynomial is constant on that piece by a dyadic decomposition and the weight-at-most-two interpolation test. If it is, enforce that its constant plus the unknown offset equals the unique permissible quadratic bit. This is an affine equation in the high variables after the previously enumerated \(q_\delta\) values. If the fragment is the full free cube, no next coordinate or splitting is needed.

The absence test checks every potentially marked profile, while inactive profiles are unmarked for both realized bit values by definition. It is both necessary and sufficient for there to be no mark strictly between the two candidate endpoints. It needs only one pinning subcube, possibly in an edge bin and possibly of length one.

## Recover the trajectory

For each candidate pair, verify the endpoint profiles, their marked quadratic values, interval bounds, and the gap scale. All symbolic constraints consist of linear equations and a constant number of quadratic equations in the shared high variables. Their feasibility is polynomial by affine elimination and the quadratic character expansion.

Under these constraints the intervening letter at each time is the unique high map of its profile, even on an inactive profile with two possible quadratic values. A polynomial-size straight-line word for the affine profile computes its product as in the earlier theorem. Compute that product on the polynomial-size union of all realized images, with the starting value also adjoined. Use the result to test the prescribed pair condition. This identifies the greatest collapsing pair by binary search, after the most recent rank-one reset if present. Transport the resulting ordinal through the remaining mark pairs, then evaluate the unmarked tail. If there is no collision, use the ordinal at the first mark. This is the same final ordered-rank argument as in the earlier theorem.

The new point is the shared free-coordinate basis across all profile fibres: the longest clipped active fragment pins precisely the low directions needed to evaluate every other shorter fragment. The proof is textual.

## What survives after a bridge compression

The marked-pair reconstruction has an explicit output stronger than an occurrence oracle. For any prescribed table of the induced ordinal map between two consecutive marks, its possible later addresses are a polynomial-size union of sets
\[
\{t\in A_\gamma: Q(t)=b_\gamma\},
\]
where each \(A_\gamma\) is an affine subspace of the binary address cube. This applies at any fixed mark-rank threshold under the same uniqueness of the unmarked action.

Indeed, each reconstructed pair case fixes the later low address and a carry partition. Its remaining high bin variables map injectively and affinely to the free bits of the later address. Each required quadratic equation in the reconstruction has the same homogeneous quadratic part in those free bits as the later mark's evaluated \(Q\). Enumerate that mark's bit, subtract its equation from all shifted-bin equations, and retain only affine constraints plus \(Q(t)=b_\gamma\). Ordinary numeric bounds on the high fields can be partitioned into a polynomial number of aligned subcubes. The unmarked intervening word and the ordinal transport table are fixed on each reconstructed case.

These affine subspaces need not have one common direction. Dropping their relationship to genuine bridge cases would make the next rank reduction hard. For an arbitrary explicit union of affine carriers, width-three endpoint evaluation is NP-hard even with \(Q=0\). Given a CNF, use one high assignment field \(H\) and a lower clause-address field. A fixed affine carrier for each clause specifies its index and the affine equations forcing all its literals false. Use a chain \(0<1<2\). At the start of each assignment send both 0 and 1 to 1 and preserve 2. At a clause slot belonging to its violation carrier, send 0 and 1 to 0 and preserve 2. Outside that carrier the clause letter is identity. At the end of the assignment send a surviving 1 to 2, while preserving 0 and 2. Padding uses identities. Every transition is nondecreasing, and the final state starting at 0 is 2 exactly when there is a satisfying assignment.

Thus an algorithm for the general rank-three bridge problem must use more structure than the existence of a polynomial-size affine-carrier representation of its normalized events.
