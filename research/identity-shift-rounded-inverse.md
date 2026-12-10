# Time-varying shift/reset register with fixed high quotient

In the active fresh-low model, suppose the high quotient \(u\) is invariant. At fixed \(u\) the remaining \(w\)-bit word \(y\) evolves as follows. If its top bit equals an affine clock bit \(B(t)\), shift \(y\) left by one bit and append the old fresh bit. Otherwise reset \(y\) to the constant word with every bit \(1-B(t)\). The fresh bit is overwritten by a quadratic clock polynomial. There is a polynomial-time suffix evaluator at exponential width and horizon, with no rank promise. This removes the time-constant requirement on \(B\) in the identity-quotient case. [How the register arises](active-fresh-low-structure.md)

## Inverse arithmetic

Given the old fresh bit \(a\), a threshold \(z\) with \(0<z<2^w\) pulls back to
\[
 z'=2^{w-1}B + \left\lfloor (z+1-a)/2\right\rfloor.
\]
The active half-chain has ordered values \(2v+a\). The other half outputs all zero or all one on the appropriate side, so the formula also gives the correct threshold when the first hit is the start of the upper half or there is no hit. Threshold zero means the full chain and \(2^w\) the empty chain. Both are absorbing in the inverse problem.

Use backward offsets \(j\), write \(B_r,a_r\) for the two clock bits at backward step \(r\), and set \(\epsilon_r=1-a_r\). Treat the first forward letter separately to account for its supplied rather than clocked fresh bit. If there has been no absorption, repeated rounded division gives
\[
 z_j=\left\lfloor
 \frac{z_0+\sum_{0\le r<j}2^r(\epsilon_r+2^w B_r)}{2^j}
 \right\rfloor.
\]
The identity follows by induction, using \(\lfloor(\lfloor x/q\rfloor+c)/2\rfloor=\lfloor(x+qc)/(2q)\rfloor\) for nonnegative integers and \(q>0\). It is enough to find the earliest \(j\) for which this hypothetical nonabsorbing formula reaches an endpoint.

Handle the first \(w\) steps directly. For \(j\ge w\), let \(C_j\) be the \(w\)-bit word of the last \(w\) values of \(B\), with \(B_{j-1}\) most significant. Let \(X_j\) be the low \(j\)-bit word whose first \(w\) bits, starting at the least significant end, are \(z_0\), and whose subsequent bits are the earlier \(B\)'s. Let \(Y_j\) have bits \(\epsilon_r\) for \(r<j\). Then
\[
 z_j=C_j+\left\lfloor (X_j+Y_j)/2^j\right\rfloor .
\]
The last term is a single carry bit. Write \(A_r\) for bit \(r\) of \(X_j\), independent of \(j>r\). It is the bit of \(z_0\) for \(r<w\) and \(B_{r-w}\) otherwise. The carry is one exactly when \(Y_j>2^j-1-X_j\). Thus it is determined by the greatest \(r<j\) for which \(a_r\ne A_r\). It is one when that mismatch has \((a_r,A_r)=(0,1)\). If there is no mismatch the carry is zero.

## Search for absorption

An absorbing index requires either an all-zero \(C_j\) and carry zero, or an all-one \(C_j\) and carry one. If a maximal run of the desired \(B\) value is \([u,v)\), the possible indices for its window are exactly \([u+w,v]\).

The carry is constant between successive mismatches of \(a_r\) and \(A_r\). The first \(w\) bits determine the initial carry for this part. For \(r\ge w\), test the scalar equality of \(a_r\) and \(B_{r-w}\). Its maximal zero-discrepancy runs, bounded by the mismatch of the desired sign or by the start of the interval, specify all corresponding carry-constant intervals. For a mismatch at \(r\) followed by an agreement run \([r+1,R)\), the carry just before step \(j\) (after \(j\) steps) is that mismatch's sign throughout \([r+1,R]\). Include the singleton case \(j=r+1\) when two mismatches are adjacent, and clip runs at the available interval boundaries.

Thus absorption feasibility with a bound on \(j\) is the intersection test for two intervals described by at most two maximal runs. It uses constant-many endpoint comparisons, with only fixed offsets bounded by \(w+O(1)\), and the fixed mismatch sign at a boundary. The shifted maximal-run test extends to these offsets as follows. In the low-offset part of an aligned block, enumerate the lowest \(O(\log(w+2))\) bits when necessary. The bounded shift then changes the remaining bits by at most one, giving a polynomial carry or borrow partition with all free bits copied. If the macro block is smaller than the shift, enumerate its offsets directly. For each macro-block index and each shifted signal there are only two possible high-index displacements, obtained by rounding the shift up or down in block units. There are constantly many signals and macro blocks, so their high-index shifts can likewise be split into polynomially many cases by enumerating their low bits and using carries on the rest.

The extremal-offset and small-support sampling arguments consequently still apply. All tests using the fresh bit have the same quadratic part in the free high bits of a run, while tests on \(B\) are affine. Endpoint comparisons have the first-difference partitions. There are polynomially many cases and at most a constant number of quadratic equations per case; Gaussian elimination and quadratic character sums decide them. Direction of time does not matter: perform shift and carry partitions on forward numerical clock addresses, and reverse the run and endpoint conditions. [Shifted maximal runs](coarse-four-fresh-low.md) · [Quadratic block elimination](quadratic-block-elimination.md)

Binary search finds the earliest absorbing index, if any. Its endpoint value is decided from its window and last mismatch. Otherwise the final hypothetical threshold is computed by reading the last \(w\) clock bits and finding the last mismatch with an interval feasibility search. Comparing that threshold to the supplied state decides the suffix threshold query; binary search on terminal thresholds recovers the entire suffix state. This argument is a written proof.
