# A density obstruction for the balanced disjointness law

Fix a row width \(B\ge2\), put \(Q=2^{B-1}\) and \(L=16(Q-1)^2\), and split \(m\) rows into \(w=\lfloor m/L\rfloor\) full blocks and a fixed nonempty remainder. In the conditional all-yes law of the balanced disjointness construction, a full block has a single distinguished pattern \(x_*=(0^{B-1},1)\) at a uniformly random position. All other rows avoid both \(0^B\) and \(x_*\). The distinguished positions are independent between blocks. The first \(B-1\) original sets have a unique common position, and conditioning on disjointness sets the last indicator there to zero. Complementing all the set indicators therefore gives \(x_*\) at that position. [Rao–Yehudayoff, Figure 1](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.CCC.2015.88)

For each full block choose one designated position in advance. Define a row penalty as follows.

- A designated row pays \(1-x_B\).
- Any other full-block row pays \(g(x)=\prod_{j=1}^{B-1}(1-x_j)\). On Boolean inputs this is \([x=0^B]+[x=x_*]\).
- Each fixed remainder row pays \(1-x_j\) for one public position \(j\) marked in its fixed value.

Let \(p(X)\) equal one minus the sum of the penalties. This is an integer multilinear polynomial of degree at most \(B-1\), and its threshold \(p(X)>0\) is sound on every raw input. The penalties are nonnegative integers, so positivity requires every penalty to vanish. Each zero row pays one in all three cases. The associated signed term list has \(O(m)\) entries of magnitude one if a product of literals is retained as one entry. The monomial expansion has coefficient norm at most \(1+m\max(2,2^{B-1})\).

Under the conditional yes law, if a distinguished pattern falls outside the designated position then that pattern pays one. If it falls at the designated position, it pays zero and every other row in the block also pays zero. Consequently the sound threshold accepts mass exactly
\[
 L^{-w}=2^{-\lfloor m/L\rfloor\log_2 L}.
\]
This gives an upper limit \(O(mB/4^B)\) on any universal density exponent justified by this particular yes law. It holds already for sums of row penalties and applies irrespective of whether the certificate proof uses discrepancy, exact equalities, or some other representation. In particular an exponent of order \(m/2^B\) for arbitrary cross-row thresholds requires a different law or an argument about whole covers. The same reasoning works at any block length \(L\) for a law with one uniformly located \(x_*\) and all other rows avoiding \(x_*\) and zero.
