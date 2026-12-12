# Both quadratic alternatives can retain rank four on thirty-two states

The sixteen-state proof uses packets whose whole image has at most three points. Already on thirty-two raw states, a jointly quadratic independent-overwrite core can have precisely four points in **each** complementary packet image, for arbitrarily long aligned packets and arbitrarily high polar clock rank.

Use state \((c,b,y_1,y_2,y_3)\), sign \(e=B(t)=t_1\), and let \(f=1-e\). The upper update above the last feedback bit is \((c,y_1,y_2,y_3)\) on \(b=e\), and \((f,c,c,c)\) on \(b=f\). Put \(J(t)=1+B(t)+Q(H)\), where \(H\) consists of the clock bits above the chosen aligned packet, and append \(J(t)+c'\), with \(c'\) the new control. This is a canonical feedback. The upper update is jointly quadratic since it selects between affine rows with the affine activity bit \(b+f\). The new feedback is the sum of a jointly quadratic row and a quadratic clock bit. The upper update is ordered by the [independent overwrite normal form](contiguous-active-block.md); appending a bit determined by the upper output preserves order.

For either fixed colour \(Q(H)\), an aligned eight-slot packet has signs \(0,0,1,1,0,0,1,1\). The two exact packet images in numerical state order are
\[
\begin{array}{c|c}
Q(H)=0 & 0,\ 12,\ 19,\ 27\\
Q(H)=1 & 1,\ 3,\ 15,\ 28 .
\end{array}
\]
In each colour the packet fixes all points in its image. Thus repetition leaves the packet map unchanged. Lean checks order, the exact images, their cardinalities and idempotence. [Lean](WidthThirtyTwoRankFour.lean) · [Axiom audit](width-thirty-two-rank-four-audit.log)

For any chosen exponent \(r\ge3\), use \(H=(t_r,t_{r+1},\ldots)\). The two colours of a \(2^r\)-slot packet are repeats of their respective eight-slot maps, so both have rank four. For example \(Q\) can be a sum of pairwise disjoint products of high clock bits. Both colours are then realized and the polar rank can be arbitrarily large. Thus increasing the aligned packet length alone cannot extend the rank-three product method to all five-bit joint-quadratic states. This is an obstruction to that method; the complexity of the full five-bit model is left open.
