# Locality and horizon bounds for opaque unions of affine spaces

Let a raw membership oracle on \(\mathbb F_2^q\) mark a union of at most \(k\) affine spaces, with the empty set allowed. A signed word has \(T\) public slots in \(\{-1,0,1\}\), each computed by an adaptive depth-\(d\) raw membership tree, and signed total exactly the nonempty bit on the promise. Fix \(1\le k\le2^q\). Set \(u=\lfloor\log_2 k\rfloor\) and \(b=2k-2^{u+1}\). Let \(r_i=q-u\) for \(k-b\) tags and \(r_i=q-u-1\) for the other \(b\). Write
\[
D=\sum_{i=1}^k(r_i+1)=k(q+1-u)-b,\qquad
P_r=\prod_{j=1}^r(2^j-1).
\]
Then
\[
d\ge D,\qquad
T\sum_{s=D}^{d}2^s\binom ds\ \ge\ \prod_{i=1}^k P_{r_i} .
\tag{1}
\]
For fixed \(k\) and locality \(d=O_k(q)\), this gives \(\log_2 T\ge kq^2/2-O_k(q)\). At \(d=D\), the per-slot coefficient bound in (1) is \(2^D\). The locality lower bound also holds for exact Boolean polynomials over characteristic two, since the decisive coefficient is odd.

## Disjoint tags and the tensor coefficient

Start with all \(2^u\) binary prefixes of length \(u\) and split \(k-2^u\) of them into their two children. The resulting \(k\) prefix regions partition the cube and are affine spaces with the stated dimensions. In each region allow an independent empty or affine support. Their union is a promised oracle, with point queries in a given region reading just that row. These dimensions maximize the sum of \(r_i+1\) among \(k\) nonempty disjoint carriers. In fact the sum of carrier sizes is at most \(2^q\), and balancing dimensions minimizes \(\sum_i2^{r_i}\) for a fixed sum of dimensions. The displayed balanced partition exhausts \(2^q\).

In the multilinear expansion of the whole word, replace the nonempty collection of queried points in each row by its affine hull. On that row's promise, the original monomial equals the indicator that the hull is contained in the row support. An empty collection in a row contributes the constant one. Grouping by the resulting tuple of hulls preserves evaluations and can only decrease coefficient mass. The expanded basis consists of all product indicators \([A_i\subseteq S_i\text{ for every }i]\), with \(A_i\) empty or affine. Its coefficients are unique: evaluate successively on increasing tuples of support sets, so at each tuple just its own coefficient remains to be determined.

For the nonempty bit of a single affine row, a hull of dimension \(r\) has coefficient \(c_r=(-1)^rP_r\). One direct verification uses \({j\brack r}_2\) for the binary Gaussian coefficient. On a support of dimension \(j\), the coefficient sum is
\[
\sum_{r=0}^{j}2^{j-r}{j\brack r}_2(-1)^rP_r
 =\sum_{r=0}^{j}(-1)^r2^{j-r}\prod_{\ell=0}^{r-1}(2^{j-\ell}-1).
\]
The right side satisfies \(S_0=1\) and \(S_j=2^j-(2^j-1)S_{j-1}\), hence is one. This is the same dimension coefficient as in the [single affine support lower bound](affine-flag-address.md).

Write \(f_i\) for that row's nonempty bit. The union bit is \(1-\prod_i(1-f_i)\), so uniqueness forces the full tagged tuple coefficient to be \((-1)^{k+1+\sum_i r_i}\prod_iP_{r_i}\). Every raw monomial contributing to that coefficient uses at least \(r_i+1\) points in each row. This proves \(d\ge D\). The empty-of-all-rows predicate has the same magnitude at that tuple.

Removing redundant repeated queries allows the usual expansion \(p=p_0+X_a(p_1-p_0)\) at a reader node, with the root variable absent from the two child polynomials. The degree-\(s\) coefficient mass is at most the degree-\(s\) mass of \(p_0\) plus the degree-\((s-1)\) masses of the children. Pascal induction gives \(2^s\binom ds\) at depth \(d\). Summing those bounds from \(D\) through \(d\) and over all slots proves (1). In particular the whole-reader mass is at most \(3^d\). Using \(P_r\ge2^{r(r+1)/2-2}\) gives the stated address bound. Lean checks the degree-slice envelope. [Lean](TaggedDegreeMass.lean) · [Axiom audit](tagged-degree-mass-audit.log)

## A small untagged case where the tagged degree is strict

For \(q=3,k=2\), the promise consists of all subsets of size at most six and the full eight-point space. Any set of at most four points is a union of two lines or singletons. Among five points, two distinct unordered pairs have the same nonzero difference, since there are ten pairs and seven nonzero differences. Those pairs are disjoint and form a four-point affine plane. A six-point set is the complement of an affine line, so it is a union of two hyperplanes. A seven-point set cannot occur, because a point missing from a union of two proper affine spaces lies in a missing affine flat of codimension at most two.

An exact polynomial of degree at most six would be fixed by the assignments of weight at most six. It is the degree-six truncation of OR, which has value \(-6\) on the full eight-point space. To repair it, add seven times the monomial on any fixed seven points. The resulting integer polynomial has degree seven and agrees with the promise. Thus the optimum degree is seven here, while the two disjoint tag degree bound is six.

## Adaptive cut queries

Assume a menu of local clipped-translation words is safe with upper terminal taboo, rank at least two and defect at most \(H\) on this entire union promise. An exact deterministic readout decides nonemptiness with \(Q\) raw reads and \(P\) adaptive label queries touching at most \(K\) public words. The one-switch cut template for each word touched at the empty input gives a transcript product for the empty-set bit, using one bounded-score test per label and one per touched word. Such a test has exact degree at most \(2Hd\) on the promise by interpolation. This gives
\[
D\le Q+2Hd(P+K).
\tag{2}
\]
Only rank and safety on the tested promise are needed, because the proof is the exact transcript polynomial. [One-switch cut and transcript product](adaptive-clipped-oracle-obstruction.md)

For the two unit shifts with identities, a height-difference score has coefficient mass at most \(T3^d\) for words of length at most \(T\). On integer values in \([-H,H]\), an interpolated Boolean test has univariate coefficient mass at most \((2H+1)(H+1)^{2H}\). Each Lagrange basis denominator has absolute value at least one, and the numerator is a product of \(2H\) linear factors of mass at most \(H+1\). Multiplication and multilinear reduction of the transcript factors therefore give
\[
\prod_i P_{r_i}\le
2^Q\left[(2H+1)\big((H+1)\max(1,T3^d)\big)^{2H}\right]^{P+K}.
\tag{3}
\]
These statements charge a readout required to work for every valid cut.

## Containment needs an affine blocking set

For \(1\le k\le q\), testing whether the marked union covers the full \(q\)-dimensional affine space has deterministic membership-query complexity exactly the minimum size of an affine \(k\)-blocking set. If a point is missing, choose one affine linear equation of each nonempty piece violated by that point. Their violated halves have an intersection containing the point, an affine space of codimension at most \(k\) wholly outside the union. It contains a codimension-\(k\) flat. Thus any \(k\)-blocking set suffices. Conversely, the complement of any codimension-\(k\) flat is the union of its \(k\) opposite hyperplanes. The full-space all-yes query transcript must meet every such missing flat, even when the queries are adaptive. This identifies the exact complexity with the classical blocking quantity. The standard lower bound \((2^k-1)(q-k+1)+1\) and explicit linear-size blocking constructions for fixed \(k\) apply directly. [Bishnoi et al., equation (1)](https://arxiv.org/abs/2301.09457) · [Bishnoi and Tomon, explicit constructions](https://arxiv.org/abs/2411.10179)

Every codimension-\((k-1)\) flat must meet a blocking set in an affine spanning set, of size at least \(q-k+2\). A partition by parallel flats gives the elementary lower bound \(2^{k-1}(q-k+2)\). For \(2\le k<q\) equality would give identical counts on all codimension-\((k-1)\) flats and hence on every pair of complementary hyperplanes. Vanishing of all nonconstant Fourier coefficients then makes the indicator of the blocking set constant. The only nonempty constant set is full, whose size strictly exceeds the stated lower bound in this regime.

An ordinary affine basis gives a particularly strong failure. Partition its \(q+1\) points into \(k'=\min(k,q+1)\) nonempty groups whose sizes differ by at most one, and take their affine hulls. Distinct subframe hulls are disjoint by uniqueness of the odd barycentric support in an affine frame. This union is as small as possible among unions of at most \(k\) affines containing the basis. In any such cover assign each basis point to one containing piece. The affine hull of each assigned subframe is contained in that piece, and these hulls are disjoint. Their size sum is minimized by using \(k'\) balanced groups. For \(k=2\) the minimal size is \(2^{\lfloor(q-1)/2\rfloor}+2^{\lceil(q-1)/2\rceil}\), although the marked points still affinely span all \(2^q\) points. Lean checks the disjoint-support step. [Lean](TaggedDegreeMass.lean)

## The full affine hull can hide the maximum

Let \(H=\{x:x_1=0\}\). The union \(H\cup\{e_1\}\) has full affine span and lexicographic greatest point \(10\cdots0\), the smallest possible maximum for a full-span support. Its affine hull has greatest point \(11\cdots1\). For every \(y\in H\setminus\{0\}\), the union \(H\cup\{e_1,e_1+y\}\) has the same affine hull and changes just one raw cell, but its greatest point is \(e_1+y\). Recovering the greatest point therefore needs at least \(2^{q-1}-1\) raw reads on the first oracle in the deterministic worst case, even with \(H\) and \(e_1\) supplied. On the promise that the second piece is a line, a uniform hidden \(y\) gives success at most \((Q+1)/(2^{q-1}-1)\) with \(Q\) raw queries: the no-hit path identifies at most \(Q\) queried candidates and can guess at most one of the others. The same bound holds with private coins by averaging. True prefix-existence probes still give the correct greedy maximum.
