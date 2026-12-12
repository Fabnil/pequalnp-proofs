# Equal-score trades for low-weight row checksums

Fix \(B\ge2\), put \(Q=2^{B-1}\), and write
\[
g(x)=Q\,\mathbf 1[x=0]+\mathbf 1[x\text{ odd}].
\]
Its Boolean degree is at most \(B-1\) by the equality of its odd and even sums. Let \(a_1,\ldots,a_m\in\mathbb Z^r\), with coordinates of magnitude at most \(W\), and let
\[
H(X)=\sum_{i=1}^m a_i g(X_i).
\]
Every all-odd table has score \(\sum_i a_i\). If for some \(1\le k\le m\)
\[
\frac{\binom mk}{(2kW+1)^r}> k!(Q-1)^k,
\tag{1}
\]
there is also a table with an empty row and exactly that score. Therefore a sound certificate which depends only on this score vector cannot accept any all-odd table. The conclusion permits arbitrary Boolean tests of the vector, including intersections of comparisons or exact equalities. It is an obstruction in the integers.

Partition the \(k\)-subsets of rows by their vector sums. There are at most \((2kW+1)^r\) classes, so one class exceeds the Erdős–Rado threshold \(k!(Q-1)^k\). Its \(Q\)-sunflower has \(Q\) pairwise disjoint nonempty petals. Each petal has the same vector sum, because the sets in the sunflower have the same vector sum and one subtracts their common core. At an all-odd table, reset the first petal to zero and the other \(Q-1\) petals to a fixed nonzero even row. Relative to its previous odd value, a row in the first petal changes its score by \((Q-1)a_i\), and each row in the other petals changes its score by \(-a_i\). The changes sum exactly to zero. The first petal is nonempty. [Classical sunflower bound, stated by Alweiss, Lovett, Wu and Zhang](https://annals.math.princeton.edu/2021/194-3/p05).

Taking \(k=O(r\log(2r(W+1)))\) large enough that \((2kW+1)^r<2^k\), the elementary criterion follows for \(m\ge 2Qk^2\) from \(\binom mk\ge(m/k)^k\). Rao's sunflower bound replaces \(k!(Q-1)^k\) in (1) by \((C Q\log(Qk))^k\) for an absolute \(C\). It suffices in that case to take \(m\ge 2C Qk\log(Qk)\). In particular polynomial coefficient bounds with a fixed number of scores allow this obstruction near \(m=2^B\) up to logarithmic factors. [Rao, Coding for Sunflowers](https://arxiv.org/abs/1909.04774) · [Bell, Chueluecha and Warnke, Theorem 1 discussion](https://arxiv.org/abs/2009.09327).

## Extension to several even deviation profiles

Suppose more generally \(H(X)=\sum_i f_i(X_i)\), with each \(f_i\) taking a constant vector \(v_i\) on odd rows. For each even row \(u\), define its deviation \(D_i(u)=f_i(u)-v_i\). Assume the even deviations of each row sum to zero. This follows from parity cancellation when the coordinates of \(f_i\) have degree below \(B\).

Assume there are bounded integer vectors \(a_i\in[-W,W]^r\) and common linear maps \(L_u\) such that \(D_i(u)=L_u a_i\). The same criterion (1) yields a negative table of score \(\sum_i v_i\). Assign one distinct even pattern, including zero, to each petal of an equal-sum sunflower. If their common parameter sum is \(a\), the change is \(\sum_{u\text{ even}}L_u a\). This equals the sum of the full even deviations of the rows within one petal, so it vanishes. In particular one can take the entire deviation profile as the parameter vector when those profiles have bounded integer entries. The rank-one profile of \(g\) gives the strongest dimension dependence above.
