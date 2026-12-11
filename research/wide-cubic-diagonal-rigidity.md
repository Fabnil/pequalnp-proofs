# Diagonal rigidity of the ordinary wide cubic phases

Let \(F(t,x)\) be a jointly cubic Boolean decoder over a field of odd characteristic, nondecreasing in the numerical raw state at every binary clock assignment. Suppose the ordinary wide upper left map occurs at some clock address \(t_L\), and the ordinary wide upper right map occurs at some address \(t_R\). These addresses may be arbitrary, including at large Hamming distance. The upper register has at least three bits and at least one lower raw bit follows it. Then there is a pair of adjacent raw clock addresses at which the ordinary left and right maps both occur. Consequently the [phase-edge rigidity theorem](wide-cubic-phase-rigidity.md) applies with respect to that raw clock coordinate.

This removes a scheduling possibility for the existing wide geometry. Placing its two arithmetic phases on opposite corners of a clock square, or separating them by other transition types, still forces the phase-edge hypothesis. Under the alignment and width conditions of the preceding phase-rigidity theorem, its obstruction to entering the ordinary live band from the least raw start therefore still applies. The conclusion depends only on the upper rows and allows changes to all lower work and scratch rows.

## A pair with a prescribed sum

Use the decreasing raw state bit order \(H,J,x_2,x_3,\ldots\). For the ordinary upper maps \(L,R\), the sum of their homogeneous quadratic parts is \(0\) in the top row, \(-H(J+x_2)\) in the next row, and \(H(x_i-x_{i-1}-x_{i+1})\) in each upper row \(i\ge2\).

We first show that any pair \(A,B\) of ordered Boolean maps whose upper rows are spatially quadratic and have precisely these rowwise sums must be \(L,R\) in either order on the upper register. For the first three rows, fix all raw input bits except \(H,J,x_2,x_3\). Orderedness passes to this four-bit chain, and the quadratic coefficient sums are unchanged because the rows have degree at most two.

Represent each row by its truth mask on the four-bit chain. The mask bit at position \(x\) is the output at numerical input \(x\). The pair table is

| First three rows of \(A\) | First three rows of \(B\) |
| --- | --- |
| \(\mathtt{fff0,ffcc,ffaa}\) | \(\mathtt{f000,0f00,ccf0}\) |
| \(\mathtt{f000,0f00,ccf0}\) | \(\mathtt{fff0,ffcc,ffaa}\) |

In these two cases the \(HJ\) coefficient of the top row of \(A\) is respectively \(-1\) and \(1\). This coefficient is independent of the frozen raw inputs, so the orientation is common to the entire cube. Reorder the names \(A,B\) so that their first three rows agree with \(L,R\), respectively.

For an interior upper row \(i\ge3\), suppose all preceding upper rows agree. Fix all bits except \(H,s=x_{i-1},u=x_i,v=x_{i+1}\). In the high half \(H=1\), the preceding left rows are constant ones; in the low half \(H=0\), the preceding right rows are constant on the frozen restriction. On \(H=0\), the preceding left rows agree when varying \(v\) for fixed \(s,u\). On \(H=1\), the preceding right rows agree when varying \(u,v\) for fixed \(s\). Hence the new rows are nondecreasing on the corresponding ties. With the required sum \(H(u-s-v)\), the only candidate mask pairs are \((\mathtt{00aa},\mathtt{ccf0})\) and \((\mathtt{ffaa},\mathtt{ccf0})\). Both give the intended right row on the whole restriction and the intended left row on \(H=0\). At the greatest raw input in \(H=0\), the left output prefix is all ones, including the new row since \(v=1\). As the preceding left rows are all ones throughout \(H=1\), order forces the new row to be one in that half as well. This completes the induction.

The tables enumerate exactly the quadratic functions by assigning their Boolean values on inputs of weight at most two and recovering their multilinear coefficients. Booleanity on the remaining inputs and the specified order conditions are tested explicitly. In characteristic at least five, every Boolean quadratic on a four-bit cube has integer multilinear degree at most two. Its third mixed differences are integers in \([-4,4]\), so their vanishing modulo the characteristic implies integer vanishing. In characteristic at least seven, differences between the specified sums and actual integer sums of two quadratic coefficients lie in \([-5,5]\), so comparison modulo the field is equivalent to exact integer comparison. Thus the three checks in characteristic three, characteristic five and integer arithmetic suffice for all odd characteristics. Passing to an extension adds no rows since Boolean values force their coefficients into the prime subfield. [Enumeration](check-wide-cubic-diagonal.py) · [Replay](wide-cubic-diagonal-replay.log)

## Complementary clocks force an edge

Fix the raw clock coordinates where \(t_L,t_R\) agree. Reorient each differing coordinate so they become the all-zero and all-one corners of the remaining cube. The pure-state cubic coefficients in each upper row are clock-independent and vanish at \(t_L\). Therefore every upper row is spatially quadratic at every clock. Its homogeneous quadratic part is affine in the raw clock. For every complementary pair \(t,\mathbf1-t\) of addresses in the remaining cube, the sum of their homogeneous parts equals the sum at \(t_L,t_R\), row by row.

By the pair classification, all complementary corners realize \(L,R\) in some order. If \(a(t)\) is the \(HJ\) coefficient of the top row, its normalized value \((1+a(t))/2\) is an affine Boolean function of the reoriented clock. Its values at the zero and one corners are zero and one. Thus it is exactly one of the raw clock coordinates in those orientations. Indeed each of its nonzero coefficients must be one, and two such coefficients would give the forbidden value two on their double unit vector. A raw edge changing only that coordinate gives both ordinary upper maps. This is the edge used by the existing phase-rigidity theorem. [Lean affine selector](ClockPhaseProjection.lean)

The finite row classifications are independently replayable by coefficient enumeration. Lean verifies the affine-projection step. The lift from the row tables to arbitrary state and clock widths is the written argument above.
