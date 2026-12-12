# Quadratic-clock products with an opposite low-rank alternative

Consider nondecreasing maps of a finite numerical chain, with polynomial-time map evaluation and exact image lists. A binary address labels its map by an affine profile of \(d\) bits and one quadratic bit over \(\mathbb F_2\). For each profile, if either alternative has rank at least four, require the other to have rank at most two. Exact interval products on a supplied state are computable in polynomial time for fixed \(d\), including binary horizons and exponential physical width. The higher ranks and images can vary by address. For \(d=O(\log N)\) the algorithm is quasipolynomial in the explicit size \(N\).

Call letters of rank at most two marks. Mark occurrence, with its table or rank specified, is tested by fixing the affine profile and the quadratic value. A gap between marks contains only rank at least three. For a full aligned cube in a gap, guess the high affine profile offset. The attainable profiles as functions of the low bits are now fixed.

If none of these profiles has a marked alternative, both alternatives have rank exactly three by the promise. Otherwise fix an attainable profile having a marked alternative and its nonempty affine fibre. Mark avoidance forces the quadratic bit to be constant on this fibre. The pure low polar form must vanish on its direction subspace, which has codimension at most \(d\). If it does not vanish there, reject. Otherwise it has rank at most \(2d\) on the whole low cube. Constancy fixes the unknown mixed slope on the fibre direction by affine difference equations. Guess slopes on a complementary basis and the high quadratic value at the cube origin. This determines the low clock by affine constraints and one quadratic equation on the high bits. Check that the reconstructed word contains no marks. Its bounded polar rank and known slopes give an affine-profile straight-line description. Evaluate its product on the union of all image lists and the supplied points by composing the two child tables of each dyadic grammar entry.

For fixed high bits this evaluates a known mark-free interval. Split it into aligned cubes, use the [rank-three algorithm](constant-profile-quadratic-bridges.md) on all-rank-three pieces, and use the reconstructed word on the others. The remaining task is to find consecutive marks whose intervening interval and later mark merge the earlier two-point image.

## Symbolic rank-three calculations in a full cube

Let \(H\) denote outer parameters, and suppose all letters on a full lower cube have rank three for the parameter values under consideration. Given a fixed ordered pair of distinct starting points, we use two kinds of symbolic certificates.

A merge certificate tests any one of the following.

1. The first physical letter merges the pair.
2. One of the ordinal bridges is constant.
3. The first nonidentity ordinal bridge merges the pair's initial ordinals after the first physical letter.
4. Two consecutive nonidentity bridges merge the earlier two-point image.

The ordinal bridge is the ordered map on three indices obtained from the images of two adjacent letters. A nonidentity bridge of rank two that does not merge a distinct pair sends that pair onto its whole image. This makes the list necessary and sufficient. In the fourth case require both bridges to have rank two. If the pair was already merged, the whole product already qualifies, and if it was distinct at the earlier bridge its image is precisely the pair used in the test.

A distinct-output certificate prescribes an output pair that is exact **whenever** the input pair does not merge. If there is no nonidentity bridge, take the original ordinals after the first letter and decode them in the last image. Otherwise prescribe the last rank-two bridge and use both its image ordinals, decoded at the last letter. Every true surviving pair gets such a certificate. The certificate can omit testing earlier collisions.

Both kinds have polynomial lists of affine-and-quadratic branches in \(H\) and extra guessed address variables. To test local occurrence, partition the binary carry and guess the two profiles and bit values. To test the first or last event, use the [extremal address bound](constant-profile-quadratic-bridges.md#sparse-extremal-addresses). The first event's receiver has at most \(d+4\) ones; the last event's source has at most \(d+4\) zeros. With that address fixed, its preceding prefix or following suffix is a union of a constant number of full dyadic cubes. Check absence of other nonidentity bridges there by symbolic full-cube motif avoidance and the boundary tests. A whole cube with no events is checked by the same motif algorithm. For a consecutive-pair merge use the [two-event search](constant-profile-quadratic-bridges.md#avoid-intermediate-events-in-full-cubes), with the shared high bin index of its two unknown events retained as an additional variable.

These enumerations work with the outer \(H\) still symbolic. In every carry case the sample values are quadratic in the common free variables, and within each dyadic subproblem the symbolic motif proof gives affine conditions and at most one quadratic equation. The number of subproblems in any branch is constant. We do not eliminate an auxiliary address variable separately and then intersect projected solution sets; all local existential variables of the branch are retained until its final feasibility test.

## Search for the last collapse

Choose bins for consecutive marks \(s<t\) using the dyadic gap search. For a unary mark its extremal point within one affine profile has few exceptional bits by the same affine-coset argument with no carry. Thus the two edge fragments of the gap together require \(O(d+1)\) aligned cubes. The other full bins add a constant number. Guess both endpoints and mark tables, and check absence of marks in all intervening cubes by the symbolic motif test for length one.

Begin with the image pair of the mark at \(s\). For a cube whose attainable profiles include a marked alternative, reconstruct the clock and apply its fixed product to the current pair. In an all-rank-three cube choose either a merge certificate or a distinct-output certificate. Stop when a merge is certified. With a distinct pair after all cubes, test whether the mark at \(t\) merges the pair. Accept an endpoint description exactly when it exhibits a merge this way and its joint branch constraints are feasible.

For a fixed parameter solution, if any earlier cube in fact merged the true pair, it stays merged through the mark at \(t\). If all earlier pairs stayed distinct, the computed pair is the true one by each distinct-output certificate. Thus a claimed merge is valid. Conversely, for an actual collapse choose exact transports for all cubes before its first collision, and the certificate in the cube where it occurs or the final test at \(t\). This proves completeness without testing symbolic noncollision in earlier cubes.

There are \(O(d+1)\) cubes, each with at most \(2^{O(d^2)}N^{O(d+1)}\) branches and \(O(d+1)\) quadratic equations per branch even without eliminating duplicates. Feasibility is tested by eliminating affine equations and expanding the remaining indicators into quadratic character sums. This gives time \(2^{O((d+1)^3)}N^{O((d+1)^2)}\), polynomial at fixed \(d\) and quasipolynomial for logarithmic \(d\). Binary bounds and bin shifts use the same carry and aligned-prefix cases as the sparse gap algorithm.

After the last rank-one mark, use its known output and only rank-two marks. Binary search finds the latest collapse. At its fixed addresses a mark-free evaluation recovers the common point. If there is no collapse, start with the actual ordinal at the first rank-two mark. All later consecutive marks preserve the surviving ordinal. Decode in the last mark image and evaluate the mark-free tail. A query without marks uses direct mark-free evaluation.

The proof is textual. The [physical application](thirty-two-state-joint-quadratic.md) uses the low-rank opposite alternative for the four-bit overwrite register with a doubled interior run.
