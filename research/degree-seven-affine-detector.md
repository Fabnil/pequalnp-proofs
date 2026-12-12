# Exact degree seven in characteristic three

For every \(q\ge3\), the nonemptiness bit on the promise of a union of at most two affine spaces in \(\mathbb F_2^q\) has exact Boolean polynomial degree seven over \(\mathbb F_3\). This holds also over any field of characteristic three. The construction uses only unlabelled configurations and works uniformly in \(q\). For \(q\le2\) the degree is \(2^q\), since all subsets are promised in those dimensions.

Retain the notation \(M=|S|\), \(F=\#\{\text{affine planes in }S\}\) and \(I=8F-2\binom M3\) from the [odd-characteristic detector](odd-affine-plane-detector.md). Let \(C_i\) for \(i\in\{6,7\}\) count the \(i\)-element subsets of \(S\) that span an affine three-dimensional space. The degree-seven formula is

\[
P_7=M-\binom M2+\binom M3-\binom M4+(M-4)F-C_6-C_7\pmod3.
\]

Each binomial count is the elementary symmetric polynomial of that degree in the membership bits. The plane term has degree four, and \(C_i\) is a sum of size-\(i\) monomials on the specified pattern. All terms vanish on the empty support. The term \((M-4)F\) counts five-point subsets containing a plane, since two distinct planes cannot overlap in three points and therefore cannot both lie in a five-point set.

## Counting six-point intersections

Let the two arms be \(A,B\), of sizes \(x,y\), and put \(z=2^{\dim(\operatorname{dir}A\cap\operatorname{dir}B)}\). Let \(\delta=1\) if they meet and zero otherwise, so \(M=x+y-\delta z\). A nonempty one-arm support can be treated as two coincident arms. Write \(N_6\) for the number of affine three-dimensional spaces \(H\) with exactly six points in \(S\). An intersection of either arm with \(H\) is an affine subspace of \(H\). If neither contains \(H\), its two intersection sizes are at most four. Their possible union sizes exclude seven, since two planes in a three-dimensional space intersect in a line or are disjoint. Thus \(S\cap H\) never has size seven. Any six or seven points of a three-dimensional affine space span it, since a proper subspace has at most four points. Consequently \(C_6+C_7\equiv N_6\pmod3\): a full three-dimensional space contributes \(\binom86+\binom87=36\), and a six-point intersection contributes one.

For an exact six-point intersection there are the following possibilities.

- Two planes meet in a line. This needs \(\delta=1\). The direction \(W\) of the common line lies in both arms and can be chosen in \(z-1\) ways. The common coset of \(W\) lies in \(A\cap B\), with \(z/2\) choices for each \(W\). Its extensions to the plane in \(A\) and the plane in \(B\) are given by a direction of \(\operatorname{dir}A/W\) outside \(\operatorname{dir}B/W\), and conversely. These have \((x-z)/2\) and \((y-z)/2\) choices. The directions are forced outside the other arm to make the intersections exactly the two planes. Such a pair of extensions produces one \(H\) of dimension three, and the two plane intersections reconstruct the choices. The count is \(\delta(z-1)z(x-z)(y-z)/8\).

- A plane in \(A\) and a disjoint line in \(B\). The line lies in the opposite translate of the plane in \(H\), so its direction \(W\) lies in the plane's direction \(D\) and in \(\operatorname{dir}B\). There are \(z-1\) choices for \(W\) and \((x-z)/2\) choices for \(D=W+\langle u\rangle\) with \(u\in\operatorname{dir}A\setminus\operatorname{dir}B\), read modulo \(W\). This ensures \(D\cap\operatorname{dir}B=W\). The plane coset in \(A\) must be disjoint from \(B\). Of the \(x/4\) cosets of \(D\) in \(A\), exactly \(\delta z/2\) meet \(B\): each such plane's intersection with \(A\cap B\) is a coset of \(W\). The line coset in \(B\) must be outside \(A\), giving \((y-\delta z)/2\) choices. Their affine hull is the counted \(H\). Conversely, in an exact six-point intersection of this type the plane and line reconstruct all choices. The count is \((z-1)(x-z)(x-2\delta z)(y-\delta z)/16\), and include the symmetric term for a plane in \(B\).

If no \(W\) can be chosen, the corresponding count is zero by the factor \(z-1\). Dimensions with no suitable plane direction have factor \(x-z=0\) or \(y-z=0\) in the orientation in question. All numerical counts are made over the integers, before reducing modulo three.

For \(\delta=0\), the sum of these terms gives \(16N_6=(z-1)xy(M-2z)\). For \(\delta=1\), it gives \(16N_6=(z-1)(x-z)(y-z)(M-z)\). Both are exactly

\[
16N_6=(1-z)I
\]

by the respective plane-score identities. In the intersecting case use \((x-z)(y-z)=xy-Mz\). This new identity eliminates the cubic-flat count without an unknown cover.

## Reduction modulo three

Write \(M=3t+\alpha\) with \(0\le\alpha<3\) and let \(\beta=t\bmod3\). In characteristic three the low coefficients of \((1+u)^M=(1+u)^\alpha (1+u^3)^t\) give \(\binom M2=\binom\alpha2\), \(\binom M3=\beta\) and \(\binom M4=\alpha\beta\). Consequently the first four terms of \(P_7\) equal \([\alpha\ne0]+(1-\alpha)\beta\). Since \(I=2F+\beta\) and \(16=1\) in this field, the complete formula reduces to

\[
P_7=[\alpha\ne0]+(z-\alpha)I.
\]

If \(\alpha=0\), the plane-score identities give \(I=z\) in both cases. For disjoint arms, \(x+y=0\) gives \(xy=-1\), and hence \(2xyz=z\). For intersecting arms, \(x+y=z\ne0\) forces \(x=y=-z\) among the two nonzero field values, so \(xy=1\) and \(xyz=z\). Thus \(zI=1\). If \(\alpha\ne0\) and \(z=\alpha\), the correction vanishes directly. If \(\alpha\ne0\) and \(z=-\alpha\), disjoint arms give \(2z-M=0\); intersecting arms give \(x+y=M+z=0\), so \(xy=-1=Mz\). In either case \(I=0\). This proves \(P_7=1\) on every nonempty promised support. The two six-count algebra identities and the finite field reductions are checked in Lean. [Lean](ThreeAffineDetectorDegree.lean) · [Axiom audit](three-affine-detector-degree-audit.log)

## Optimality and uniform slot cost

In a fixed affine three-dimensional cube every subset of size at most six is a union of two affine spaces. At sizes at most four, use pairs or singletons. Among any five points there are ten unordered pairs and only seven nonzero pair differences. Two pairs of the same difference must be disjoint and give a plane. This plane and the leftover one or two points cover a five- or six-point set. The full eight-point set is also promised. A multilinear polynomial of degree at most six would be the degree-six truncation of the ordinary OR polynomial, since the promised assignments of weight at most six uniquely determine all those coefficients by Boolean Möbius inversion. Its value at the eight-point assignment is \(-6\), equal to zero in characteristic three, proving the lower bound. Restricting all points outside this cube to zero transfers it to every \(q\ge3\). This is the small-cube lower argument for integer signs, reduced in characteristic three. [Small untagged cube](affine-union-mass-obstruction.md#a-small-untagged-case-where-the-tagged-degree-is-strict)

To realize \(P_7\) by a cyclic word, each plane can be indexed by its first three points and each three-dimensional space by its canonical affine frame. In the latter space enumerate its constant number of subsets of size six or seven. Every such subset has a unique spanning cube, so its monomial is counted once. Canonical frame checks and the point/triple/quadruple terms take polynomial time in \(q\) with \(4q+O(1)\) index bits and at most seven raw calls per signed modular letter. The degree lower bound makes seven sharp among cyclic \(\mathbb Z/3\mathbb Z\) translations whose signed modular total is the bit and whose letters use adaptive membership queries: every \(d\)-read letter has an exact multilinear polynomial of degree at most \(d\) over \(\mathbb F_3\). The matching upper still uses three states and exact full rank. [Cyclic midpoint forcing](odd-affine-plane-detector.md#forced-readout-with-a-full-rank-cyclic-trajectory)
