# Polynomial-length ordered clocks with any constant fraction of the row width

For every fixed \(0<\delta<1\), there are safe fixed-probe clocks over the two saturated unit shifts for all sufficiently large \(B=m\) that have polynomial horizon and width, rank at least two on every input, and at most \(d=\lfloor\delta B\rfloor\) raw reads at each transition. At each address the read set is predetermined and lies in one row. The probes take both polarities of the no-empty-row predicate. The construction is nonuniform.

For fixed \(0<\delta\le1/2\) one can take \(T\le m^{2/\delta+o(1)}\). More generally at \(d\ge C\sqrt{B\log(m+1)}\), \(d\le B\), the same argument gives
\[
 \log T=O\bigl(\log(B+1)+(B/d)\log(m+1)\bigr).
\]
The constants in the second bound are absolute. The count of local terms, with each term of absolute value at most one, is what controls the horizon. Expanding these terms into individual raw monomials need not preserve a polynomial count.

## A bounded score for a thinned row

Fix \(0<p\le1/2\), \(r=(1-p)/p\), and \(0<\eta<1\). There is a real function \(g\) on \(\{0,\ldots,B\}\) with
\[
 \max_j |g(j)|\le K=\eta^{1-r},\qquad
 \left| \mathbb E_{J\sim\operatorname{Bin}(w,p)} g(J)-[w=0]\right|\le\eta
 \quad(0\le w\le B).
\tag{1}
\]
This is the bounded-score consequence of the lower estimate in Proposition 9 of Polyanskiy, Suresh and Wu, *Sample complexity of population recovery*, COLT 2017. Their \(\epsilon\) is the erasure probability \(1-p\). Here the estimator is applied to every fixed Boolean row, with no assumption about an input distribution. For completeness, the duality step is as follows. [Primary paper, Eq. (26), (30) and (39)](https://proceedings.mlr.press/v65/polyanskiy17a/polyanskiy17a.pdf#page=10)

Let \(A_{w,j}=\Pr[\operatorname{Bin}(w,p)=j]\). For a real vector \(u\), form \(F(z)=\sum_w u_w z^w\). The coefficient vector of \(F(1-p+pz)\) is \(A^\mathsf T u\). On the complex unit disc, \(F\) is bounded in absolute value by \(\|u\|_1\), and on the disc centered at \(1-p\) of radius \(p\) it is bounded by \(\|A^\mathsf T u\|_1\). Under \(z=(s-1)/(s+1)\), those circles are the images of \(\Re(s)=0\) and \(\Re(s)=r\); \(s=1\) maps to zero. The Hadamard three-lines theorem in this strip gives
\[
 |u_0|=|F(0)|\le
 \|u\|_1^{1-1/r}\,\|A^\mathsf T u\|_1^{1/r}.
\]
For nonzero \(u\), if \(t=\|A^\mathsf Tu\|_1/\|u\|_1\le\eta^r\) the right-hand side is at most \(\eta\|u\|_1\); otherwise it is at most \(K\|A^\mathsf T u\|_1\). Thus \(|u_0|\le\eta\|u\|_1+K\|A^\mathsf T u\|_1\). This is precisely the separating-functional condition for \(e_0\) to belong to the compact convex set \(A[-K,K]^{B+1}+[-\eta,\eta]^{B+1}\). This proves (1). When \(p=1/2\), the direct choice \(g(j)=(-1)^j\) already has zero bias and \(K=1\).

## A deterministic list with a cap on every read set

Take \(\eta=1/(16m)\). Choose a public random mask \(S\subseteq[B]\) with independent inclusion probability \(p\). A row of weight \(w\) then has observed count \(J=\sum_{j\in S}x_j\) with law \(\operatorname{Bin}(w,p)\). If \(|S|>d\), instead contribute zero and read nothing. On other masks draw a public uniform threshold \(R\in[-1,1]\) and contribute \(+1\) if \(R\le g(J)/K\), \(-1\) otherwise. Call this signed contribution \(Z(x)\). Its expectation multiplied by \(K\) is the bias-controlled row estimate with the oversized masks removed. Uniformly over rows, the removal changes the expectation by at most
\[
 K\Pr[\operatorname{Bin}(B,p)>d].
\tag{2}
\]
Choose \(p\) so this is at most \(\eta\).

Now take \(N\) independent pairs of masks and thresholds. For each fixed row the contributions lie in \([-1,1]\), so the usual bounded-variable concentration and a union bound over the \(2^B\) possible rows yield a single deterministic list with
\[
 \left|\frac K N\sum_{a=1}^{N} Z_a(x)-[x=0]\right|\le3\eta
 \quad\text{for every row }x,
 \qquad
 N=O\bigl((B+1)K^2\eta^{-2}\bigr).
\tag{3}
\]
Indeed, \(2^{B+1}\exp(-N\eta^2/(2K^2))<1\) suffices for empirical error at most \(\eta\). The chosen list is public and reused for every row. A valid slot stores its mask and the Boolean lookup table comparing its threshold to \(g(j)/K\) for possible integer counts \(j\). Thus every letter uses just a stored Boolean table and the queried count. This gives a polynomial-size nonuniform description for fixed \(\delta\). Addressing here uses that public list rather than a succinct generator.

There is also randomized polynomial-time preprocessing for fixed \(\delta\). Take rational \(p\) of polynomial bit length in the same range, enlarge \(K\) to a rational bound at most \(2K\), and find a rational \(g\) by finite linear programming with the stated box constraints. Round the public sampling threshold to a uniform grid with spacing at most \(\eta/K\). This adds at most \(\eta\) to the expected row error in the scale of (3). Using \(\eta=1/(32m)\), the resulting total row error \(4\eta\) remains below \(3/(16m)\). An additional \(O(K^2\eta^{-2}\log(1/\gamma))\) samples suffice for the entire list to have that error bound with probability at least \(1-\gamma\), by the same union bound. The asymptotic read and horizon estimates are unchanged for fixed \(\gamma\).

## Transfer to two signed-height excursions

Let \(S(X)=\sum_{i=1}^m\sum_{a=1}^{N} Z_a(X_i)\), and use the integer comparison
\[
 P(X)=\left\lfloor\frac{N}{2K}\right\rfloor-S(X)>0.
\]
By (3), on a table with no empty row, \(|S(X)|\le3N/(16K)\). On a table with an empty row, \(S(X)\ge13N/(16K)\). Taking \(N\ge4K\), there is a strict separation even after rounding the public offset. A sound comparison for the complementary case is \(1-P(X)>0\), since \(P\) is integer. Each comparison is a sum of \(O(mN)\) signed local terms, padding the public offset with constant terms, and the magnitude of every partial sum is \(O(mN)\). Use one excursion for each comparison in the [clipping construction](threshold-cover-clock-converse.md). Exactly one excursion crosses the public peak. The same rank and safety proof applies, with length and width \(O(mN)\). Unlike the usual construction with separate empty-row scores, the complementary comparison needs only one excursion here. Lean checks the finite aggregation and strict sign transfer. [Lean](ApproximateEmptyCountGuard.lean) · [Audit](approximate-empty-count-guard-audit.log)

For \(d\ge C\sqrt{B\log(m+1)}\), take \(p=d/(2B)\). The binomial mean is \(d/2\), and the probability in (2) is at most \(e^{-d/6}\), whereas \(\log(K/\eta) = r\log(16m)=O((B/d)\log(m+1))\). A large enough absolute \(C\) therefore makes (2) at most \(\eta\). For the sharper fixed-fraction estimate with \(B=m\) and \(0<\delta\le1/2\), take \(p=d/B-C_\delta\sqrt{\log m/B}\). The read tail is \(m^{-\Omega(C_\delta^2)}\), which also gives (2) for a suitable fixed \(C_\delta\). Here \(r=1/\delta-1+o(1)\), so \(mN=O(m(B+1)(16m)^{2r})=m^{2/\delta+o(1)}\). If \(\delta>1/2\), the \(p=1/2\) parity scores give \(T=O(m^3 B)\), hence \(O(m^4)\) for square tables.
