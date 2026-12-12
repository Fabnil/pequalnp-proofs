# A single affine flag makes rank-three quadratic-clock products NP-hard

Consider an ordered word on five states. A letter is specified by two affine clock bits, one quadratic clock bit, and membership in a single affine subspace of the binary clock. It is NP-hard to compute the exact endpoint from a given start, even though every letter has rank at most three. With two additional affine phase bits the value can be forced in every coherent cut of a safe graph. This separates the one-flag model from the [algorithm with only a bounded affine profile and scalar quadratic colour](constant-profile-quadratic-bridges.md), conditional on \(\mathsf P\ne\mathsf{NP}\).

## The clock and the geometric test

Use the standard encoding of graph three-colourability by nonvanishing affine pairs
\[
  (\ell_i(a),m_i(a))\ne(0,0),\qquad 0\le i<k .
\]
The candidate \(a\) gives two bits per vertex. The tests forbid a zero vertex colour and equal colours at each edge, using the two coordinates of the colour and of the XOR of endpoint colours respectively. There are polynomially many tests. [Garey, Johnson and Stockmeyer](https://doi.org/10.1016/0304-3975(76)90059-1)

In decreasing significance the clock fields are
\[
  (a,g,x,z,h,y).
\]
The two affine phase bits are \(g,h\); \(z\) is an independent noise bit used in the quadratic. The fields \(x,y\) have \(k\) bits. In \(y\) bit \(y_0\) is the least significant. In \(x\) bit \(x_0\) is the **most** significant. Use the flag
\[
  V(a,x,y) \quad\Longleftrightarrow\quad
  x_i=m_i(a)+y_i\quad(0\le i<k).
\]
This is one affine subspace of the full clock, with both phase bits and the noise bit free. Put
\[
 Q(a,z,y)=z+\sum_{i=0}^{k-1}(\ell_i(a)+\ell_{i-1}(a))y_i,\qquad \ell_{-1}=0.
\]
It has joint degree at most two.

For a fixed candidate, a sentinel is the flagged address with \(y=1^k\) and \(h=0\); its high \(x\)-field is \(E(a)=m(a)+1^k\). There is one sentinel in each noise value, and the immediate next address has \(h=1\). For a different flagged source with \(h=0\), let \(j\) be the first zero of \(y\) from the low end. Incrementing the numerical address changes exactly the \(y\) bits through \(j\) and leaves \(h\) zero. The quadratic difference across that edge is \(\ell_j(a)\), by telescoping. Both endpoint colours are zero in exactly one noise value if \(\ell_j(a)=0\), and never if \(\ell_j(a)=1\).

The source's high \(x\)-field agrees with \(E(a)\) at all indices \(i<j\) and first differs at \(j\), precisely because the significance order in \(x\) is reversed. Its \(x\)-field is smaller than \(E(a)\) exactly if \(m_j(a)=0\). Thus it occurs before **both** sentinels if \(m_j(a)=0\) and after both if \(m_j(a)=1\), irrespective of the noise choice. A bad edge is a flagged source with \(h=0\) and colour zero followed by a slot of colour zero with \(h=0\). A bad edge before the sentinels exists exactly if at least one required pair \((\ell_j(a),m_j(a))\) vanishes. In the reverse direction, for any index \(j\) set the lower \(y_i\)'s to one and \(y_j=0\), choose the other \(y\)'s arbitrarily, set \(x\) from the flag, and choose the noise bit to get colour zero. At \(x=E(a)\), the only flagged value of \(y\) is \(1^k\), so no bad edge starts there.

## An ordered scan with three-point images

Use the ordered states
\[
  0=\text{accepted},\qquad 1=\text{previous flagged colour one},\qquad
  2=\text{no relevant previous flag},\qquad
  3=\text{previous flagged colour zero},\qquad 4=\text{failed}.
\]
For each candidate, \(g=0\) repeats the reset table \((0,2,2,2,2)\). When \(g=1\) and \(h=0\), let \(b\) be 1 if the current slot is flagged with colour one, 3 if it is flagged with colour zero, and 2 if it is unflagged. Use the table
\[
  (0,b,b,\,4 \text{ if } Q=0 \text{ else } b,\,4).
\]
When \(g=1\) and \(h=1\), use \((0,0,2,2,4)\). Every one of these tables is nondecreasing and has rank at most three. In the scanning phase states 0 and 4 are fixed.

On the live track, the \(h=0\) slots record the claimed previous-event code and detect exactly the bad edges defined above. An \(h=1\) slot can accept only when the preceding slot recorded a flagged colour one in an \(h=0\) slot. Such a change from \(h=0\) to \(h=1\) occurs only across an overflow of \(y\), so the only positive triggers are at sentinels. A sentinel has quadratic colour one in exactly one of its two noise choices. Every necessary bad edge for the current candidate precedes both sentinels, and there are no bad edges between the two sentinel copies. Thus the candidate block ends at 0 for a valid colouring and at 4 otherwise, except that 0 persists if an earlier candidate has already been accepted. Start the word at state 2. The full endpoint is 0 precisely when some colouring is valid.

The specification length is polynomial in the graph size and the actual address length is \(\lvert a\rvert+2k+3\). No table depends on the index \(i\) except through the affine equations defining \(V\) and the scalar quadratic. The local letter table has a constant-size domain of labels.

## A safe forced query

Add two most significant section bits. Run the original scan in section 0. In section 1 repeat the idempotent router \((2,2,2,2,4)\). In section 2 repeat the original scan with all its tables conjugated by the reversal \(x\mapsto4-x\). In section 3 repeat any ordered idempotent projection fixing 0 and 4 and of rank at most three. The flag and quadratic are unchanged. Probe state 0 immediately before the router, with initial state 2 and terminal taboo \(\{0\}\).

If a colouring exists, the initial path enters the probe and is routed to 2. The reflected scan ends at 4, so it is safe. If no colouring exists, the initial path goes to 4 before the router and stays there through the reflected scan, since the original scan fixes 0. The hypothetical probe instead routes to 2 and reaches the taboo under reflection. Every coherent cut is therefore forced to assign the answer at that probe.

## Variable endpoint avoidance

The same construction gives NP-completeness without a state machine. Ask whether some candidate \(a\) has no bad edge in its scanning prefix ending at the first sentinel \((x=E(a),z=0,h=0,y=1^k)\). This endpoint is affine in the candidate. The cutoff argument above proves hardness for the single motif whose source is flagged at \(h=0,Q=0\) and whose receiver has \(h=0,Q=0\). For a given candidate, test for a bad edge by splitting the numerical increment into carry cases. In each case the flag is an affine system. The two colour tests differ by an affine equation, leaving at most one quadratic equation. Binary bounds split into aligned cubes. This gives a polynomial test, and guessing the candidate gives NP membership. Thus variable clipped intervals can already create hardness even when the affine flag and the single quadratic are explicitly specified.

The forced-query reduction uses one supplied graph per instance. The [shared graph construction](shared-affine-flag-forced-cuts.md) uses an additional state and a fixed address projection to encode a whole verifier. Both constructions use the affine flag in the clock description.

[Lean](AffineFlagScanner.lean) checks monotonicity, rank, and the local flags and sentinel updates. The geometric cutoff at the sentinel and the complexity implication are mathematical text proofs. [Axiom audit](affine-flag-scanner-lean-audit.log) · [Finite replay](check-affine-flag-scanner.py) · [Replay output](affine-flag-scanner-replay.log)

## The obstruction with a common three-point image skeleton

The same answer can be obtained with rank four exactly on one affine carrier and a common three-point image skeleton at every scanning layer. Redefine the sole flag to be \(U=V\cap\{g=1,h=0\}\). In the rank-three construction the old flag is used only at these scanning letters, so passing from \(V\) to this narrower flag by itself changes no table. On \(U\) replace the two tables by
\[
  Q=0:\ (0,2,3,4,4),\qquad Q=1:\ (0,1,1,2,4).
\]
Both colours then have rank four on exactly the same affine carrier \(U\). Their images contain the common ordered skeleton \(\{0,2,4\}\) and one exceptional point, respectively 3 or 1. Every other scanning table has image exactly \(\{0,2,4\}\). The preparatory reset has rank two.

At a flagged scanning slot an actual trajectory is in state 0, 2 or 4. The preceding slot in the same \(h=0\) segment could not be flagged: incrementing \(y\) at fixed \(x\) changes the flag equations. If the slot starts that segment, its predecessor has \(h=1\) and clears the live buffer, or is in the preparatory reset. Thus any live input at the flagged slot is 2. The new tables agree with the original tables on \(0,2,4\) and are nondecreasing. Induction gives exactly the same trajectory from the specified start. The safe forced query survives the same modification since its router supplies state 2 and the reflected proof only uses paths from the reflected start or its absorbing extreme. For the safe graph the exact carrier consists of \(U\) in the two scan sections, which is still affine since sections 0 and 2 have the same least significant section bit.

This gives hardness from a single carrier and a common normal skeleton even together. The two high alternatives on the carrier both have rank four, so this version does not require them to have opposite low rank. The unmodified rank-three scanner above remains the separate hardness result for the unrestricted one-flag model.
