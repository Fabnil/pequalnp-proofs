# A constant-degree odd-characteristic detector for two affine components

Let the membership bits \(X_y\) on \(\mathbb F_2^q\) mark an empty set or a union \(S\) of at most two affine spaces. For every fixed odd prime \(p\), the nonemptiness bit has an explicit polynomial of degree at most \(5(p-1)\) over \(\mathbb F_p\), independent of \(q\). The polynomial uses no decomposition, affine frame, dimensions, or component labels. It is invariant under affine coordinate changes. In characteristic three this bound is ten. The same polynomial works in any extension of \(\mathbb F_p\) because its two input statistics take values in the prime field.

## Points, triples, and planes

Use three raw-membership polynomials

\[
M=\sum_y X_y,\qquad B=\sum_{\{a,b,c\}}X_aX_bX_c,\qquad F=\sum_{H\text{ an affine plane}}\prod_{y\in H}X_y,
\]

where the triples are unordered and distinct and an affine plane has dimension two over \(\mathbb F_2\). Their integer values are \(M=|S|\), \(B=\binom M3\) and the number \(F\) of affine planes inside \(S\). Define \(I=8F-2B\). We prove that for nonempty promised \(S\), at least one of \(M,I\) is nonzero modulo every odd prime. On one nonempty affine arm, \(M\) is a power of two and already works.

For two nonempty arms \(A,B_0\) with directions \(U,V\), put \(x=|A|\), \(y=|B_0|\), \(z=2^{\dim(U\cap V)}\), and \(\delta=1\) when the arms intersect and zero otherwise. Then \(M=x+y-\delta z\). Planes contained in an individual arm contribute

\[
\frac{x(x-1)(x-2)+y(y-1)(y-2)-\delta z(z-1)(z-2)}{24}.
\]

Indeed every three distinct points of an affine space span exactly one plane, each plane contains four unordered triples, and planes in the intersection are subtracted once. For the remaining planes \(H\), neither arm contains \(H\). Its intersections with the two arms are then proper affine subsets, each of size at most two. They cover four points, so they are two complementary lines. In particular neither intersection has a point in the other arm. The lines have a common direction \(W\le U\cap V\) of dimension one. Conversely any pair of \(W\)-cosets with one in \(A\setminus B_0\) and the other in \(B_0\setminus A\) forms a plane contained in the union and in neither arm. Thus the mixed-plane count is

\[
(z-1)\frac{(x-\delta z)(y-\delta z)}4.
\]

This accounts also for a plane with several points in the intersection of the arms. If an arm contains three points of a plane it contains the whole plane, so such a plane belongs in the individual-arm terms. In the mixed case the two intersections must be disjoint.

Expand and simplify these identities **over the integers**, including \(6B=M(M-1)(M-2)\). The exact result is

\[
I=\begin{cases}
xy(2z-M), & \delta=0,\\
(M-z)(Mz-xy), & \delta=1.
\end{cases}
\]

When \(M=0\) modulo \(p\), these expressions reduce respectively to \(2xyz\) and \(xyz\), both nonzero. Subtracting the triple count before reduction is important at \(p=3\). The integer formula for \(F\) alone has a denominator divisible by three. The corrected statistic needs no such division in the field. This also covers contained or coincident nonempty arms; in those cases \(M\) itself is a power of two.

It follows that

\[
P(X)=1-(1-M^{p-1})(1-I^{p-1})
\]

is exactly the nonemptiness bit. Both statistics vanish on the empty set, and Fermat's theorem gives one on every nonzero statistic. Since \(M\) has degree one and \(I\) degree at most four, the stated degree follows; if needed, multilinearize on Boolean inputs without increasing degree. Lean checks the integer cancellation, the two field nonzero implications, and the detector equations. The enumeration of mixed planes and the uniform indexing below are written proofs. [Lean identities](OddAffinePlaneScore.lean) · [Axiom audit](odd-affine-plane-score-audit.log)

The polynomial can be summed by a fixed binary index of length \(O_p(q+1)\) with at most \(5(p-1)\) reads per unit term. For \(F\), choose three points \(a<b<c\) and keep the index only if their implied fourth point \(d=a+b+c\) satisfies \(c<d\). This picks each plane just once. For \(B\) use \(a<b<c\) directly. Use a field for the summand type and pad the three statistics to a common public length if necessary. For powers and products use concatenated factors' slot fields and multiply the signs and membership bits for the corresponding term. There are constantly many factors for fixed \(p\). The decoder uses only the current slot, constant-size field operations and point arithmetic.

## Forced readout with a full-rank cyclic trajectory

Use the \(p\) states of \(\mathbb Z/p\mathbb Z\), allowing cyclic translations rather than order-preserving clipped shifts. For a verifier \(V(x,y)\) with \(n\) data bits, assume its witness support is a union of at most two affine spaces for every \(x\). Make a public row for every \(x\) and every prefix query. Pinning a prefix preserves the promise. The row's forward word applies the translation given by each indexed summand of \(P\) on that restricted support, so its net translation is the nonemptiness bit. Follow the forward word with the negative of its reverse list. All whole rows then have identity product and the full graph has rank exactly \(p\). The one public start is zero and the forbidden terminal state is one. The actual full path ends at zero.

Read state one at a row's midpoint. For a nonempty row the actual path reaches this state. For an empty row a path from it through the current suffix and all following blocks reaches the forbidden finish. Therefore **every** coherent cut gives prefix extendibility at this position. A graph for the whole data length has layer address width \(n+O_p(q+1)\), uses no advice or selected witnesses, and has at most \(5(p-1)\) raw reads per local letter. In the ordinary cut circuit model the usual \(q\) successive prefix queries give a witness on feasible inputs with \(qg+2\) gates from a \(g\)-gate cut, and an additional query gives the feasibility flag. The case \(p=3\) uses three states and ten raw reads.

This is a separation of ordered and cyclic transition models in the raw-oracle setting. For the same two-arm promise, exact integer signed words require linear reads per letter and quadratic logarithmic horizon at linear locality. The adaptive extension of that lower bound also excludes a fixed number of probes with constant raw locality and constant rank defect in the specified clipped-translation model with an upper terminal taboo, even without requiring an exact final signed word. The comparison is a restriction on transition algebra and indexed raw access, independent of whether the verifier happens to admit a short circuit by another representation. [Integer-word and cut-query lower bounds](affine-union-mass-obstruction.md)

## A rank-only contrast on unrestricted witness supports

For an arbitrary Boolean verifier support, the same cyclic construction applied to \(M^{p-1}\) forces the bit that its size is nonzero modulo \(p\). Now \(p-1\) reads per letter suffice, with \(O_p(q+1)\) address bits beyond the row. This gives \(\mathsf{Mod}_p\mathsf P\)-hardness of a forced midpoint within the resulting uniform full-rank cyclic-permutation family for arbitrary polynomial-time verifiers. Evaluating the forward residue is a modular count of addressed summands, so the generated family also has that uniform upper bound. Constant full rank by itself does not enforce the bounded-span behavior used for ordered shifts.

There is a quantitative comparison to the **anchored** ordered setting. On the full Boolean cube of \(N=2^q\) raw flags, an exact real polynomial for the nonconstant \(\mathrm{MOD}_p\)-nonzero predicate has degree at least \(N-p+2\) when \(N\ge p\). Average multilinear coefficients over variable permutations to get a polynomial \(R(t)\) in Hamming weight of no greater degree. The polynomial \(R(t+p)-R(t)\) has \(N-p+1\) distinct roots at integers \(0,\ldots,N-p\) and has degree one less than \(R\), since \(R\) is nonconstant in characteristic zero. This proves the bound. For ordered unit shifts and idles with signed span at most \(H\), a public sentinel at or before the probe that reaches the forbidden top on every raw input gives the backward probe label as a threshold of the bounded signed suffix displacement. The displacement has degree at most \(d\) when a slot uses at most \(d\) raw reads. Interpolation on \([-H,H]\) gives probe degree at most \(2Hd\). Thus such an anchored ordered single-probe reduction needs \(2Hd\ge N-p+2\). This last inference uses the sentinel and the upper taboo. [Anchored backward label](robust-seed-boundary.md)
