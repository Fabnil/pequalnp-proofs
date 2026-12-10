# Rank-stable vector shifts for ordered idempotent letters

Let \(f_b\), indexed by \(b\in A=\mathbb F_2^d\), be nondecreasing idempotent self-maps of a common finite chain and common rank \(r\). Consider an affine vector clock \(\sigma+\sum_i c_i t_i\) and the corresponding full word on the \(f_b\)'s. Let \(P_b\) track its product with offset \(b\). Starting at \(P_b=f_b\), processing bits from least to most significant gives the update
\[
P_b \longmapsto P_{b+c_i}\circ P_b.
\]
The ranks cannot increase. We characterize when all components preserve their original ranks.

## Feasible shifts from image transversals

Two rank-\(r\) ordered maps are compatible if the image of each meets every fibre of the other in exactly one point. Put
\[
S=\{c\in A:\ f_b\text{ and } f_{b+c}\text{ are compatible for every } b\}.
\]
A prefix of the update sequence preserves all ranks exactly when each cumulative coefficient sum \(c_1+\cdots+c_j\) belongs to \(S\).

Indeed, on a rank-preserving prefix with cumulative shift \(s\), the map \(P_b\) has the original kernel of \(f_b\) and the image of \(f_{b+s}\). This holds at the start. At the next step, the rank of \(P_{b+c}\circ P_b\) is preserved exactly when the image of \(f_{b+s}\) meets every fibre of \(f_{b+c}\). Reindexing \(b+c\) shows that rank is preserved in all components exactly when the new shift \(s+c\) belongs to \(S\). The total quantification over \(b\) includes both directions since shifts over \(\mathbb F_2\) are their own inverses. On success, composition preserves the original kernel of \(f_b\) and the new image is that of \(f_{b+c+s}\), completing the induction.

## Pointwise order makes the shift set a subgroup

Suppose further that the letters are totally ordered pointwise. For an idempotent rank-\(r\) map \(f\), write its image in increasing order as \(v_{f,0},\ldots,v_{f,r-1}\), and its fibre thresholds as \(\theta_{f,j}\) for \(1\le j<r\). In particular \(v_{f,j-1}<\theta_{f,j}\le v_{f,j}\).

If \(f\le g\) are compatible, then their image points are coordinatewise ordered by comparing the two maps on any shared image transversal. Their thresholds satisfy \(\theta_{f,j}\ge\theta_{g,j}\): if \(\theta_{f,j}<\theta_{g,j}\), pointwise order at \(\theta_{f,j}\) forces \(v_{f,j}\le v_{g,j-1}\). Compatibility also gives \(v_{g,j-1}<\theta_{f,j}\le v_{f,j}\), a contradiction. Conversely, coordinatewise increasing image points and decreasing thresholds give compatibility. The own-image inequalities together with those coordinate comparisons show \(v_{g,j-1}<\theta_{f,j}\le v_{g,j}\) and \(v_{f,j-1}<\theta_{g,j}\le v_{f,j}\) for each \(j\). These are the two transversal conditions. In particular, increasing chains of compatible ordered pairs compose.

If \(f\le h\) are compatible, the intervals \([v_{f,j},v_{h,j}]\) are disjoint and ordered: \(v_{h,j}<\theta_{f,j+1}\le v_{f,j+1}\). Every map \(g\) in the pointwise family between \(f\) and \(h\) sends the two endpoints of each such interval into that interval, by the bounds \(f\le g\le h\) and compatibility of the endpoints. As its rank is exactly \(r\), it is constant on each interval, and its image has exactly one point in each. Hence all maps between the compatible endpoints are pairwise compatible. This interval property together with transitivity along increasing sequences proves that compatibility is an equivalence relation with convex classes on the pointwise family.

Therefore \(S\) is a subgroup: inclusion of \(b+s\) in the same compatibility class as \(b\), for every \(b\), is a condition closed under sums of shifts. These hypotheses hold for the original letter indices if they are tape symbols stored in fixed raw bit positions of one ordered rectangular map. At any fixed persistent input, the numerical order of two raw states with different tape symbols is the numerical order of those symbols, regardless of their placements among the persistent bits.

Consequently, if the clock coefficients \(c_i(x)\) are affine in the candidate \(x\), preserving the initial ranks of such a pointwise family imposes only an affine system on \(x\). With a bounded number of tape bits, construct the subgroup directly from the tuple; each cumulative coefficient test is linear membership. This covers preservation of the initial rank, and does not give an upper bound after first moving to a lower-rank tuple. In fact, comparable idempotents \(f=(0,0,0,3)\) and \(g=(1,1,3,3)\) already have incomparable products \(fg=(1,1,1,3)\) and \(gf=(0,0,3,3)\), so pointwise comparability is not a general invariant of the update.

## Why the subgroup matters

For an arbitrary ordered tuple outside that pointwise hypothesis, \(S\) can be nonaffine. On the five states \(0,\ldots,4\), a rank-two letter is described by \((l,c,u)\), with output \(l\) below threshold \(c\) and \(u\) at or above it. For \(b=00,01,10,11\), take
\[
(0,1,4),\quad (0,2,3),\quad (0,4,4),\quad (1,3,4).
\]
These are idempotent and their feasible set is \(\{00,01,10\}\), by the transversal check. Given a sequence of affine pairs \(s_i(x)=(L_i(x),M_i(x))\), set \(s_0=0\) and \(c_i=s_i+s_{i-1}\). All ranks preserve exactly when every \(L_i(x)M_i(x)=0\). This expresses arbitrary gate constraints with candidate-supplied gate values. For example \(y=xz\) is equivalent to \(y(1+x)=0\) and \(x(y+z)=0\). Tests requiring an affine equation use one factor identically one. Thus in this abstract four-letter model there exists a rank-preserving candidate exactly when the verified formula has a satisfying assignment. The tuple does not have the pointwise ordering required of letters obtained by overwriting tape bits of one ordered map, and this reduction does not establish a joint-degree-two realization of those letters.
