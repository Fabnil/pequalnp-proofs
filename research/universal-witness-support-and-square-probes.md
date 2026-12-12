# Exact witness lifts over all fields and a factorial bound for square probes

A single integer arithmetic circuit can have all of the following properties for bipartite perfect matching. Its size and total degree are polynomial in the number of vertices.

1. Over every field it is the exact decision function on the full Boolean cube. Every monomial in the formal polynomial has support containing a perfect matching.
2. On the coordinate face of each perfect matching it restricts identically to the square of that matching monomial, with coefficient one. Over every ordered field its output is positive exactly when the nonzero support contains a perfect matching, for arbitrary field-valued inputs.
3. A polynomial-size collection of division-free arithmetic outputs certifies and recovers an actual matching by nonadaptive equality tests and Boolean gates, over every field and every extension.

Thus these properties, together with polynomial-size witness search, do not imply a polynomial-size arithmetic circuit for the normalized minimum witness layer. That layer is the permanent. The same construction also gives a restricted extraction bound independent of the general arithmetic lower bound. Recovering the squared matching monomials by linearly combining scalar rescalings of squared determinant probes needs at least \(n!\) probes, even with arbitrary weights. The bound applies to any rational postprocessing regular at the common zero of the probes.

## An exact lift from an isolated signed witness

Write \(X_S=\prod_{e\in S}X_e\). Let \(\mathcal W\) be a family of \(d\)-element subsets of an \(N\)-element ground set, where \(1\le d\le N\). Suppose that
\[
H(X)=\sum_{S\in\mathcal W}\varepsilon_S X_S,\qquad \varepsilon_S\in\{1,-1\},
\]
has a polynomial-size division-free arithmetic circuit over the integers. For perfect matching, the ground set is the \(n^2\) potential edges, \(d=n\), and \(H=\det(X)\).

There are \(J=N+1\) fixed weight assignments \(w_j:E\to[2N]\) such that whenever a support \(U\subseteq E\) contains a witness, at least one assignment gives a unique minimum-weight witness inside \(U\). The isolation lemma gives probability at least \(1/2\) for each positive support when the edge weights are independent uniform integers in \([2N]\). By a union bound on the at most \(2^N\) supports, \(J\) independent trials fail on some positive support with probability at most \(1/2\). These integer assignments depend on the ground witness family alone. They work simultaneously across all fields. Existence of the list is nonuniform. Drawing \(N+h\) assignments instead gives a randomized compiler that chooses a valid list with probability at least \(1-2^{-h}\). [Mulmuley, Vazirani and Vazirani, *Matching Is as Easy as Matrix Inversion*](https://ics.uci.edu/~vazirani/MVV.pdf)

Use \(W=2Nd\) and form the homogeneous degree-\(d\) coefficient polynomials
\[
D_{j,k}(X)=[t^k]H\bigl((X_e t^{w_j(e)})_e\bigr),\qquad 0\le k\le W .
\]
Simulate each arithmetic gate of \(H\) on its coefficient array in \(\mathbb Z[X][t]/(t^{W+1})\). Truncated convolution at each multiplication gives a division-free size bound \(O(J(W+1)^2(s+N+1))\) for the whole array from a circuit of size \(s\). This bound does not require low formal degree at intermediate gates of the circuit for \(H\).

For arbitrary \(x\) over a field let \(U\) be its nonzero support. The array vanishes on negative supports, as every entry is a signed sum of witness monomials. If \(S_0\) is the unique lightest witness in \(U\) for \(w_j\), the corresponding coefficient has value \(\varepsilon_{S_0}x_{S_0}\), which is nonzero. This argument only uses the support and works over every field of any characteristic. In particular, for positive Boolean \(x\) an entry equals \(1\) or \(-1\). Hence the integer polynomial
\[
P(X)=1-\prod_{j,k}(1-D_{j,k}(X)^2)
\]
has exactly the desired \(0/1\) value on the full Boolean cube of every field. Its degree is at most \(2dJ(W+1)\). Negative support faces make \(P\) identically zero, including with arbitrary allowed variables on those faces. The use of the isolated unit coefficient avoids a field-size-dependent test for nonzero values.

The same fixed arithmetic circuit can output
\[
D_{j,k;e}=D_{j,k}(X)-D_{j,k}(X|_{X_e=0}).
\]
This retains precisely terms whose witness contains \(e\), equivalently \(X_e\partial_e D_{j,k}\). At a nonzero isolated coefficient on any field input, \(D_{j,k;e}(x)=D_{j,k}(x)\) exactly for edges of the isolated witness. If \(x_e=0\), the marked coefficient is zero in every bucket, isolated or not. For matching, form the mask using these equalities at every nonzero bucket and check that each row and column is matched exactly once. A mask passing the check is a real witness within \(U\). At least one bucket passes on every positive support. Evaluating and comparing the array and all marked entries is nonadaptive. Only the final polynomial-size Boolean selection among certified masks branches on their truth values. The weighted coefficient and marking operation implements the classical isolation-and-minor witness recovery. The difference here is the fixed table over all support masks and the arbitrary-field input guarantee. [Mulmuley, Vazirani and Vazirani, Sections 3–4](https://ics.uci.edu/~vazirani/MVV.pdf)

For bipartite matching, validity of a proposed weight table on a given Boolean support is decidable in polynomial time. Find a minimum-weight perfect matching for each candidate weighting, then delete each of its edges separately and recompute the minimum to test uniqueness. Any distinct optimum must omit one of the deleted edges. Thus existence of a valid table extending a given partial table encoding is in \(\Sigma_2^{\mathsf P}\), by guessing the rest and universally checking supports. If \(\mathsf P=\mathsf{NP}\), binary prefix search produces a valid fixed table deterministically in polynomial time. The unconditional construction above needs only nonuniform advice or randomized generation.

## Combining exact Boolean correctness and robust support

Let \(T=e_{d+1}((X_e^2)_e)\), the elementary symmetric polynomial of order \(d+1\), and set
\[
Q=H^2+T\sum_{j,k}D_{j,k}^2 .
\]
Over every ordered field, \(Q=0\) on negative supports. A positive support of size \(d\) is itself a witness and gives \(Q=x_U^2>0\). On a larger positive support \(T>0\), as at least one product of \(d+1\) positive squares is positive and the other products are nonnegative. At least one term in the sum of squares is also positive. Moreover \(Q\) restricts on every witness face identically to \(X_S^2\), over every field. On a \(d\)-coordinate face the factor \(T\) vanishes identically, and at most one term in \(H\) survives.

Let \(B\) be the sum of the coefficients of \(z^h\) for \(h\ge d+1\) in \(\prod_e(1-X_e+zX_e)\). It is the Boolean threshold for at least \(d+1\) edges over every field and vanishes formally on all supports of at most \(d\) variables. Let \(E_0=\sum_e(X_e^2-X_e)^2\). Over an ordered field \(E_0=0\) exactly on the Boolean cube. The claimed integer lift is
\[
R=(1-B)^2Q+B^2(P^2+QE_0).
\]
On a Boolean point with at most \(d\) true coordinates it has value \(Q\) and is correct from the witness face restriction. On any other Boolean point it has value \(P^2=P\). On a positive ordered-field input the first term is positive if \(B\ne1\). When \(B=1\), either \(E_0>0\), so that \(QE_0>0\), or the input is Boolean and \(P=1\). Only nonnegative terms are added. Each negative support makes \(P\) and \(Q\) both identically zero, hence also \(R\). Since any monomial survives formal restriction to its own coordinate support, all monomials of \(R\) are witness-supported. On a witness face \(B\) vanishes identically and \(R=X_S^2\). Elementary symmetric functions and threshold coefficients are computed by the ordinary coefficient dynamic program, so \(R\) uses polynomially many gates over \(\mathbb Z\) and has polynomial total degree.

No term of \(Q\) below degree \(2d\) is nonzero, and its degree-\(2d\) component is \(H^2\). The correction using \(T\) has degree \(4d+2\) when nonzero. The lowest possible degrees of \(B,P,E_0\) are at least \(d+1,2d,2\), respectively. Consequently \([{\rm degree}=2d]R=H^2\).

For perfect matching the degree-\(n\) component after Boolean multilinearization of \(R\) is \(\operatorname{perm}_n(X)\). Indeed, only its minimum supports can contribute and each gives coefficient one. An extraction with polynomial overhead from the stated properties, even given the small witness recovery circuit, would contradict the permanent lower bound in characteristic other than two. The extension-field assertion here refers to the vector of zero-test and witness outputs. The scalar robust positivity assertion uses an ordering. [Earlier fixed-field exact lifts](exact-sound-decision-lifts.md) · [Hrubeš, *On Hardness of Multilinearization*](https://eccc.weizmann.ac.il/report/2015/067/) · [*VP ≠ VNP over every field*, Theorem 1.1](https://hexagonmath.org/pdf/2611.00954v1#page=2)

## A factorial lower bound for exact rescaled square probes

Let \(F\) have characteristic different from two. Let \(A_1,\ldots,A_q\) be arbitrary \(n\)-by-\(n\) matrices over \(F\), and suppose
\[
\operatorname{perm}\bigl((X_e^2)_e\bigr)
=\sum_{j=1}^q a_j\det(A_j\odot X)^2
\tag{1}
\]
as polynomials, where \(a_j\in F\) and \(\odot\) is entrywise multiplication. The size measure counts the number of probes. There are no restrictions on the constants, signs of the weights in ordered fields, or zero entries of the scalings.

For a perfect matching \(M\) write \(v_j(M)=\prod_{e\in M}A_{j,e}\) and let \(G_{M,N}=\sum_j a_j v_j(M)v_j(N)\). The coefficient of \(X_M^2\) on the right of (1) is \(G_{M,M}\). For \(M\ne N\), the multigraph union of \(M,N\) consists of doubled common edges and disjoint nontrivial alternating cycles. Each ordered pair of perfect matchings with that union arises by choosing independently which of the two alternating edge sets on each cycle goes to the first matching. For \(c\) cycles there are \(2^c\) such ordered decompositions. The product of the two permutation signs is unchanged by a flip. On a cycle with \(h\) left vertices a flip composes the first permutation with an \(h\)-cycle and the second with the corresponding inverse, so their sign factors multiply to one. Also, \(v_j(M)v_j(N)\) depends only on the multigraph union. Therefore the coefficient of \(X_M X_N\) on the right is
\[
2^c\,\operatorname{sgn}(M)\operatorname{sgn}(N)\,G_{M,N}.
\]
The factor multiplying \(G_{M,N}\) is nonzero over \(F\). Coefficient equality in (1) gives \(G_{M,N}=0\) for \(M\ne N\) and \(G_{M,M}=1\). But \(G\) is a sum of \(q\) rank-one matrices, so \(q\ge \operatorname{rank}(G)=n!\).

Taking one scaling per matching, zero outside that matching and one on it, shows sharpness for arbitrary scalings. Over the reals the classical Godsil–Gutman average using independent random entry signs is another exact expectation representation. The rank bound says that no weighted finite choice of fewer than \(n!\) probes can realize that expectation as a formal identity for all \(X\). This is a bound on the number of terms in this exact averaging model, rather than a variance or sampling-error bound for one fixed input. [Barvinok, *New Permanent Estimators via Non-Commutative Determinants*, Section 1](https://sfi-edu.s3.amazonaws.com/sfi-edu/production/uploads/sfi-com/dev/uploads/filer/5d/08/5d08e803-cac1-4345-af1c-c4e985ae7eae/09-08-030.pdf#page=3)

The same lower bound holds for a rational circuit in the values \(R(A_j\odot X)\) alone, with scalar coefficients and denominator nonzero at the common zero of its inputs, when the result is \(\operatorname{perm}((X_e^2)_e)\). The degree-\(2n\) homogeneous component of its formal expansion is a linear combination of \(\det(A_j\odot X)^2\), because all terms of order at least two in the probes start at degree \(4n\) or higher. The argument also works if each scaling entry is chosen by a rational function of the previous probe values regular at their common zero. In the lowest possible degree each such entry contributes only its constant term. Access to \(X\) in the final postprocessor and singular rational operations are outside this bound. For border linear combinations, the same rank bound follows from the minors of \(G\), which is a linear function of the coefficients on union monomials over this field.

The coefficient argument applies to higher powers. For \(r\ge 1\), replace the squares throughout (1) by \(2r\)-th powers and require \(\binom{2r}{r}\ne 0\) in \(F\). To obtain the coefficient of \(X_M^r X_N^r\), each nontrivial cycle must use one alternating orientation in exactly \(r\) of the \(2r\) determinant factors. This gives \(\binom{2r}{r}^{c}\) decompositions, with constant sign product \(\operatorname{sgn}(M)^r\operatorname{sgn}(N)^r\). The resulting identity matrix has entries \(\sum_j a_j v_j(M)^r v_j(N)^r\). Its rank again forces \(q\ge n!\).

Lean verifies isolated witness and marked bucket recovery, the universal unit detector, positivity of the blend, invariance of both permutation signs and scaling products on a shared multigraph union, and the weighted rank-one bound. Isolation, the circuit compilation, the alternating-cycle decomposition count and the polynomial coefficient application are written proofs. [Lean isolation](IsolatedWitnessBuckets.lean) · [Audit](isolated-witness-buckets-audit.log) · [Lean square probes](MatchingSquareProbes.lean) · [Audit](matching-square-probes-audit.log)
