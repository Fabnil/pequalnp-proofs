# Polynomial evaluation with one extra slot per alternating half

In the active overwrite regime \(R=1-B\), suppose the affine control \(B\) flips at every aligned half of length \(K\), where \(K=s+1\) is the power of two immediately above the payload length \(s\). The fresh bit is quadratic in the binary address. The suffix trajectory and suffix-safe cut can be evaluated in deterministic polynomial time. This includes examples with exponentially many nonabsorbing renewals. [Inverse rules](beta-zero-long-short.md) · [Medium example](beta-zero-medium-many-renewals.md)

Use the ordered five-threshold menu at the checkpoint \(s\) backward steps into each complete run. Outer labels 0 and 4 absorb. The live labels \(1,2,3\) are the near endpoint in the lower control half, the shared threshold, and the near endpoint in the upper half. The full macro consists of the one residual slot of the old half followed by the first \(s\) backward slots of the current half. The incomplete ends and the original supplied fresh bit are handled directly; this leaves only the complete macro intervals. [Five-threshold checkpoints](active-overwrite-five-thresholds.md)

## The only relevant macro tests

For a half of sign \(b\), let \(F\) be whether its first ordinary fresh write equals \(b\), and \(L\) whether its last ordinary fresh write equals \(b\), both in forward order. Let \(U\) mean all its ordinary fresh writes are opposite \(b\). The old residual inverse slot uses the last ordinary fresh write of the current half, by the one-letter lag. Since the old sign is opposite \(b\), it reaches the old endpoint from a near input exactly when \(L=1\).

On the first \(s=K-1\) reverse slots of the current half, put \(E=\sum_{r<s}2^r\mathbf 1[a_r=b]\). Their lagged addresses are the first \(K-1\) ordinary addresses of the half in reverse order. Thus the top bit of \(E\) is \(F\). A near input that survived the old residual starts at distance \(W-1\) from the new endpoint and hits it by the checkpoint exactly when \(E=0\). A shared input at the old checkpoint renewed in the single old residual slot, entering the new run at midpoint. Its distance is \(W/2\), and it hits if and only if \(F=0\). A shared threshold produced by the old residual renews at the first current slot and does not hit by the checkpoint.

For a \(0\to1\) macro these computations give the following output triples on labels \(1,2,3\). The \(1\to0\) table is their reflection under \(i\mapsto4-i\).

| Condition on the current half | Triple |
| --- | --- |
| \(L=1,\ F=1\) | \((0,1,3)\) |
| \(L=1,\ F=0\) | \((0,2,3)\) |
| \(L=0,\ F=1\) | \((1,1,3)\) |
| \(U\) | \((2,2,4)\) |
| \(L=F=0,\ \neg U\) | \((1,2,3)\) |

In the fourth row \(L=0\) and \(E=0\) together mean that all ordinary values are opposite, exactly \(U\). Consequently a \(U\) macro sends every surviving live input to the shared label 2 and kills the near label whose control equals \(b\).

Between \(U\) macros, label 2 stays until the first \(F=1\), which sends it to the near label with control \(c=1-b\). That control is then fixed until absorption or another \(U\). A non-\(U\) macro kills a near label precisely when its sign is opposite \(c\) and \(L=1\). At the next \(U\) a still-live near label is killed precisely when that \(U\)'s sign equals \(c\).

## Search bad gaps between successive reset macros

Number the complete half addresses in reverse order by complementing the forward half-index bits over their full cube. Restrict the result to the queried interval. This preserves the degree of every scalar polynomial. A prefix before the first \(U\) and a tail after the last \(U\) are evaluated directly by searching for first departure and first kill, using the table. If the very first \(U\) is reached live it either kills or resets to 2.

For the remaining pairs of successive \(U\)'s at \(p<q\), a bad gap is exactly the following event. There is a first \(F=1\) at some \(d\) strictly between \(p,q\). Its control is \(c=1-B(d)\). Either a subsequent \(e\) strictly between \(d,q\) has \(L(e)=1\) and \(B(e)=1-c\), or \(B(q)=c\). In both cases the absorption is on the side \(c\).

The sites of \(U\) admit a useful single-polynomial parametrization. Expand the ordinary fresh polynomial in the \(k=\log_2 K\) low bits of an address. Its pure low quadratic coefficients are fixed and must all vanish for \(U\) to occur. All linear low coefficients are affine functions of the high half-index, and must vanish there. Hence the possible half-indices form one affine subspace. Its increasing enumeration is affine in the free bits: solve the pivot variables in increasing significance, so each pivot value depends only on more significant free variables. On these ordered coordinates the remaining condition for \(U\) is a single quadratic bit, the ordinary first mark opposite the sign. Consequently the gap between successive \(U\)'s is a maximal zero run of a scalar quadratic polynomial in the compressed coordinates, or comprises two consecutive compressed indices with no interior. The physical half-index of either endpoint is an affine function of its compressed coordinate.

The first \(F=1\) at \(d\) is equivalently the right endpoint of a maximal zero run of \(F\) containing \(p\). Indeed \(F(p)=0\) at any \(U\) site. The left endpoint of this zero run is allowed to be zero, the boundary of the clock cube. The zero-run enumeration and verification still work there with a fixed block-edge endpoint and no sample before the boundary. The functions \(F,L\) themselves are scalar quadratics at the first or last ordinary addresses of the half.

We can therefore search bad gaps by means of at most two simultaneous maximal-run descriptions and the optional local witness \(e\). Enumerate the dyadic size, endpoint offsets and bounded carry cases for each run as in the quadratic run test. In each run separately the sampled polynomials have a common pure high quadratic part, leaving linear tests and one quadratic equation. Conjoining the two run cases, the local tests and the supplied interval bounds gives affine constraints and a constant number of quadratic equations. To compare any two binary addresses, including their affine decoded physical indices, choose the first differing bit or equality and impose the corresponding linear bit constraints. This requires polynomially many cases since only constantly many comparisons are made. After Gaussian elimination, count common zeros of the constant number of quadratic equations by the corresponding fixed-size character expansion and polynomial-time quadratic Walsh sums. Existence tests and interval binary search give the earliest bad gap and its absorption side. If all gaps survive, the tail starts from the shared state. [Quadratic maximal-run test](binary-quadratic-four-state-product.md#find-maximal-constant-runs-with-prescribed-endpoints)

The macro table and gap search are proved in text.
