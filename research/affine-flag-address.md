# Optimal local reads and nearly optimal addresses for affine support

Let the raw oracle \(X\) mark an unknown subset of \(\mathbb F_2^q\). It is promised to mark either the empty set or one affine subspace. Its dimension, equations and any point of the space are all unspecified. Consider a fixed length \(T\) word of letters in \(\{-1,0,1\}\) which, on the promise, has signed total \(1\{X\ne\varnothing\}\), with each indexed letter computed by a deterministic depth-\(d\) membership-query tree. The query order and the number of occurrences of a given raw cell may vary arbitrarily across addresses.

For every such word,
\[
d\ge q+1,\qquad T\,3^d\ \ge\ \prod_{j=1}^{q}(2^j-1).
\]
Conversely, a uniformly addressable word exists with exactly this \(q+1\) upper bound on membership reads, all signed prefix heights in \([0,1]\), and
\[
\log_2 T\ \le\ q(q+1)/2+2q+2.
\]
The decoder takes polynomial time in \(q\) and the cost of the membership calls. For \(d=q+1\), the upper and lower bounds on the number of address bits therefore agree to \(O(q)\). The lower bounds concern exact signed total. They do not assume that the word maintains a bounded span.

## Pairing ordered flags

An affine flag is a chain of strictly nested nonempty affine spaces. Include the empty flag as the root. The children of a flag are obtained by appending a strict superspace to its last space, or by appending any nonempty affine space at the root. Order the children by decreasing dimension and break ties in a fixed, computable order. Traverse this rooted tree as follows. In the forward order place the node first, then each child subtree in its reverse order. The reverse order is exactly the reverse of this list. Starting at the root in forward order makes the orientation at a flag depend only on the parity of its length.

Emit zero for the empty flag. A nonempty flag is active if its largest space lies inside the marked support, and otherwise emits zero. An active flag of odd length emits \(+1\), and one of even length emits \(-1\). If the support \(S\) is empty, every letter is zero. If \(S\) is nonempty affine, temporarily retain the root while filtering the list to flags entirely inside \(S\). For each flag \(C\) that omits \(S\), pair it with \(C,S\). At \(C\), the child \(S\) has the largest possible dimension among active children and is the only one of that dimension. It has no active descendants. In forward orientation \(C\) and \(C,S\) are adjacent with \(C\) first. In reverse orientation they are adjacent with \(C,S\) first. In both cases the even member comes first. Thus all flags occur in adjacent even–odd pairs, with the root in the first pair. Omitting the root gives alternation \(+,-,+,\ldots,+\). This is the ordering step that controls every prefix, in addition to canceling the Euler sum. [General cone lemma](opaque-coset-gray-cuts.md)

For a largest space \(a+\operatorname{span}(b_1,\ldots,b_r)\), membership of the \(r+1\) points \(a,a+b_1,\ldots,a+b_r\) exactly tests containment in \(S\). These tests suffice by affine closure and need no information about a basis of \(S\). The largest space is the only one whose membership must be checked.

## Unranking with quadratic address length

When the last space is \(a+V\), its strict superspaces correspond to the positive-dimensional linear subspaces of the quotient \(\mathbb F_2^q/V\). Use a deterministic reference complement to \(V\), for example the vectors zero on the pivot coordinates of the reduced row echelon basis of \(V\). In quotient dimension \(f\) let \(F(f)\) be the number of flags continuing a specified current space, counting the empty continuation. With Gaussian binomial coefficients, these counts are
\[
F(0)=1,\qquad F(f)=1+\sum_{r=1}^f {f\brack r}_2 F(f-r).
\]
At the root the number is \(T=1+\sum_{r=0}^q 2^{q-r}{q\brack r}_2 F(q-r)\). Every child at a given dimension has the same subtree size. At each unranking step use these counts to skip whole dimension groups and divide by the chosen subtree size to identify a child and its offset. Account for reverse order by reflecting the offset within a subtree before applying its forward decoder.

Subspaces of a fixed dimension \(r\) in \(f\) coordinates can be unranked in reduced row echelon form. A pivot sequence \(p_1<\cdots<p_r\) contributes \(2^{\sum_j(f-p_j-(r-j))}\) codes in one-based coordinates. The exponent counts free entries to the right of the pivots in nonpivot columns. A pivot-prefix dynamic program sums these weights over suffixes and unranking skips their blocks, then decodes the bits of the selected matrix. For affine root children, multiply the count by the \(2^{q-r}\) base representatives, one vector zero at the pivots for each coset. This needs polynomially many operations on polynomial-bit integers and uniquely specifies every flag. The decoder can form the final basis by adjoining the successive quotient directions.

Every affine flag extends to a complete one. A complete affine flag chooses a starting point in \(2^q\) ways and successive one-dimensional quotient directions in \(\prod_{j=1}^q(2^j-1)\) ways. Each complete flag has at most \(2^{q+1}\) subflags. The resulting upper bound on \(T\), rounded up for padding, gives the stated address estimate. Padding slots emit zero.

## The coefficient that forces a long word

Expand a depth-\(d\) signed query tree as a multilinear real polynomial in the raw membership bits. Its degree is at most \(d\) and the sum of the absolute values of its coefficients is at most \(3^d\). The latter follows from the recursion \(p=(1-X_a)p_0+X_a p_1\). Its coefficient norm is at most \(2\|p_0\|_1+\|p_1\|_1\), and multilinear reduction cannot increase the norm.

On the promise, a nonempty monomial on a set of named points equals the indicator that their affine hull belongs to the marked space. Group terms by that hull. This retains a constant term and one coefficient \(c_A\) per nonempty affine space. Grouping does not increase the coefficient norm. The constant is zero, by the empty input. The equations
\[
\sum_{A\subseteq S} c_A=1
\]
for each nonempty affine support \(S\) fix the coefficients uniquely by induction on dimension. Translation and invertible linear change of coordinates preserve the equations, so the coefficient depends only on dimension. A hull of dimension \(q\) needs at least \(q+1\) points.

To compute its coefficient, let \(s=|S|\). The polynomial counting its \(r\)-dimensional affine subspaces, on the allowed cardinalities, is
\[
G_r(s)=\frac{s\prod_{i=0}^{r-1}(s-2^i)}
                  {2^r\prod_{i=0}^{r-1}(2^r-2^i)} .
\]
The numerator counts ordered affine independent frames in \(S\), and the denominator counts frames spanning one \(r\)-space. The value is zero on the empty support and on spaces of smaller dimension. Thus \(\sum_{r=0}^q c_r G_r(s)\) has degree at most \(q+1\), vanishes at zero, and equals one at \(2^0,\ldots,2^q\). Its leading coefficient is that of \(1-\prod_{i=0}^q(1-s/2^i)\), namely \((-1)^q2^{-q(q+1)/2}\). Only \(G_q\) contributes to this coefficient, giving
\[
c_q=(-1)^q\prod_{j=1}^q(2^j-1).
\]
It is nonzero, proving the read bound. On summing \(T\) letter polynomials the reduced coefficient norm is at most \(T3^d\), proving the horizon bound. Since \(\prod_{j=1}^q(1-2^{-j})\ge1/4\), the bound gives \(\log_2 T\ge q(q+1)/2-d\log_2 3-2\). [Lean interpolation](AffineFlagInterpolation.lean) · [Axiom audit](affine-flag-interpolation-audit.log)

## Ranked cuts and the promise boundary

For a verifier \(V(x,y)\) with this affine-or-empty property for every \(x\) of the public length, restricting \(y\) to any prefix preserves the property. Take one forward flag word and its reverse-negated copy for each \(x\) and each prefix. The blocks have zero signed total and common band one. On four states, append one up shift, start at state one, and forbid state three at the end. The two adjacent protected tracks force state two at each block midpoint to report prefix extendibility. The full rank is three, and a \(g\)-gate cut gives a witness selector with \(qg+2\) gates. The compiler uses affine structure and membership only. It contains no list of the basis or of optimal witnesses.

For two quantified blocks, apply the same idea at each level if the semantically selected rows are affine-or-empty at every context. For an existential block select the true children, and for a universal block select the false children. Each flag's eligibility can be tested by at most \(q_i+1\) child calls at that block. Conjoin their eligibility words at the child level using the reverse-tile product. This gives a band-two deterministic word and hence exact rank two on four states. At more fixed levels use the same recursion, with the product of the per-level \(q_i+1\) factors in the decoder budget. [Layered substitution](quantified-gray-shift-cuts.md)

The promise must hold on all the public blocks of a given shared graph. A disjunction of two unknown affine pieces is already outside the simple flag argument. On the three marked points \(00,01,10\), each pair spans a line, and there is no marked affine plane. Even with an exact containment test the active flag sum is \(3+3-6=0\), while the support is nonempty. A separate hypothesis or cancellation scheme is needed for that extension.
