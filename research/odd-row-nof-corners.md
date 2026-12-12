# Sound NOF cylinders on odd rows are restricted-corner-free sets

Take \(m\ge1\) rows of \(B\ge2\) Boolean bits. Player \(j\) sees all columns except \(j\). A cylinder intersection is sound if it contains no raw table with a zero row. On the restriction that every row is odd, drop the last column and identify the tables with \(V=(\mathbb F_2^m)^{B-1}\). Write \(\chi(u)\) for the odd table recovered from \(u\in V\). The last column is \(\mathbf1+\sum_{j<B}u_j\).

## Exact equivalence

For \(A\subseteq V\), the following statements are equivalent.

1. There is a sound cylinder intersection whose restriction to odd tables is exactly \(\chi(A)\).
2. There are no \(u\in V\) and \(h\in\mathbb F_2^m\) such that all \(B\) points
   \[
      u,\ u+e_1\otimes h,\ \ldots,\ u+e_{B-1}\otimes h
   \]
   belong to \(A\), and for some row \(i\), \(h_i=1\) and \(u_{j,i}=0\) for all \(j<B\).

For a raw table \(Y\), write \(u\) for its first \(B-1\) columns and \(h_i\) for its even-row indicator. Each view has a unique odd completion. For the last player it is \(\chi(u)\). For player \(j<B\), changing the missing column by \(h\) gives \(\chi(u+e_j\otimes h)\). The indicated condition on row \(i\) is exactly that \(Y_i\) is zero.

Let the \(j\)-th cylinder consist of the raw tables whose view missing \(j\) appears in \(\chi(A)\). Their intersection is the smallest cylinder intersection containing \(\chi(A)\). It consists exactly of the raw tables all of whose odd completions belong to \(\chi(A)\). Its restriction to odd tables is exactly \(\chi(A)\), proving the equivalence.

Lean checks the unique repairs, membership in the minimum cylinder intersection, the difference of the two repairs, and the equivalence for a marked zero row. It also checks the degree-sum implication from Chevalley–Warning used below. [Lean](OddRowCylinder.lean) · [Axiom audit](odd-row-cylinder-audit.log)

These are ordinary finite-field corners with an extra condition on a row in the direction's support. Existing bounds for sets with *no* corners cannot be applied to this weaker forbidden-pattern hypothesis. For comparison, the 2025 quasipolynomial upper bound concerns unrestricted two-dimensional corners in finite abelian groups. [Jaber, Liu, Lovett, Ostuni and Sawhney](https://arxiv.org/abs/2504.07006)

## Why negatives with only a few even rows can be insufficient

First consider only negative tables whose rows other than the zero rows are odd. Partition the odd tables by the numbers of their copies of each of the \(B\) singleton row patterns. Some class \(A\) has uniform odd mass at least \((m+1)^{-B}\). If \(Y\) has one or more zeros and every other row odd, its odd completions turn all zeros into different singleton patterns for the different players. The \(B\) count vectors cannot agree. Thus the minimum cylinder intersection extending this \(A\) rejects every negative table of the specified type.

More generally let \(Q=2^{B-1}\). Partition the odd tables by their entire histograms on \(\mathbb F_2^{B-1}\). Some histogram class has mass at least \((m+1)^{-Q}\). If all odd completions of \(Y\) belong to one class, the histogram of the base rows in \(u\) restricted to the even mask \(h\) is unchanged by translation by every \(e_j\), since the histogram outside the mask is unchanged. If this mask is nonempty, each of the \(Q\) patterns must occur there equally often. Thus no negative table with fewer than \(Q\) even rows can be accepted by the minimum cylinder intersection extending the class. The minimum \(Q\) is attainable whenever the class contains at least one copy of every odd pattern. Choose one row of every pattern as the mask. The common translation preserves the full histogram for each player, and the mask includes a base zero pattern so that \(Y\) has a zero raw row.

For a smaller family of histogram statistics, use prescribed sums of Fourier characters \((-1)^{\sum_{j\in J}u_{j,i}}\) over the rows. Every tracked nonempty \(J\) must have zero character sum over the mask if all odd completions satisfy the same statistics, by comparing to a player in \(J\). Tracking all \(J\) of size at most \(s\) implies the nonempty mask is a uniform \(s\)-wise independent multiset of patterns. Its size is at least \(2^s\). It is also at least \(\sum_{\ell\le\lfloor s/2\rfloor}\binom{B-1}{\ell}\), since the character vectors of degree at most \(\lfloor s/2\rfloor\) then form a nonzero pairwise orthogonal family when evaluated on its rows. Some class defined by these \(\sum_{\ell=1}^s\binom{B-1}{\ell}\) statistics has mass at least \((m+1)^{-\sum_{\ell=1}^s\binom{B-1}{\ell}}\), since each character sum has at most \(m+1\) values.

## A sharp obstruction for affine restrictions

If \(A=a+L\) is a nonempty affine subspace of \(V\), the equivalence above allows it to have odd mass at most

\[
2^{-\lceil m/(B-1)\rceil}.
\]

Indeed set \(K=\{h:e_j\otimes h\in L \text{ for every }j<B\}\). If \(h\ne0\) belongs to \(K\), take a row where \(h_i=1\). Starting from any point of \(A\), adding a suitable sum of the \(e_j\otimes h\) moves within \(A\) to a point \(u\) with all first \(B-1\) bits zero at row \(i\). All its other corner points also remain in \(A\), contrary to soundness. Thus \(K=0\). If \(L\) has codimension \(r\), each inverse-image subspace \(\{h:e_j\otimes h\in L\}\) has codimension at most \(r\), so \(m=\operatorname{codim}K\le(B-1)r\).

The bound is attained. Partition the \(m\) rows into \(B-1\) groups \(G_j\) of size at most \(r=\lceil m/(B-1)\rceil\). In each group number slots from \(1\) to its size. For each slot \(s\le r\), impose that the sum, over all groups with that slot, of the bit in the group's own column \(j\) at its row in slot \(s\) equals zero. These \(r\) constraints are independent, with a balanced partition having a nonempty largest group of size \(r\). For a direction \(e_j\otimes h\), membership in \(L\) forces \(h\) to vanish on \(G_j\), so \(K=0\). The minimum cylinder extension is therefore sound.

## Low-degree equations exclude large singleton counts

Suppose the odd restriction \(A\) of a sound cylinder intersection is cut out by a system of \(\mathbb F_2\) polynomial equations whose degrees sum to \(D\). Each table in \(\chi(A)\) then has at most \((B-1)D\) rows of each singleton type.

By permuting columns it suffices to consider the singleton in the last column. Replacing which column is dropped is an affine change of coordinates on odd tables, so the degree sum cannot increase. Fix an accepted anchor and let \(S\) be the rows where this singleton occurs. For each of the \(B-1\) other players substitute \(u+e_j\otimes h\) in the defining equations, with variables \(h_i\) only for \(i\in S\) and all other entries of \(h\) set to zero. The sum of the degrees of this new system is at most \((B-1)D\). Its solution set contains \(h=0\). If \(|S|>(B-1)D\), it also contains a nonzero \(h\). Indeed the parity of its number of solutions is the sum over all \(h\) of the product of \(1+f(h)\) over the new equations \(f(h)=0\). That product has degree below \(|S|\). Every monomial misses a variable and therefore sums to zero in \(\mathbb F_2\). This is the Boolean case of Chevalley–Warning. Any nonzero solution has its support among rows with all base bits zero, so the exact equivalence above contradicts soundness.

Let \(Q=2^{B-1}\) and let the rows be independent and uniform among odd patterns. The number of singleton rows has the binomial law \(\operatorname{Bin}(m,B/Q)\). If \(D\le m/(2(B-1)Q)\), then acceptance implies that this number is at most half of its mean. The Chernoff bound gives accepted mass at most \(\exp(-Bm/(8Q))\). Under a law supported entirely on singleton rows, every such equation system with \(D<m/(B(B-1))\) accepts none.

More generally the proof only needs an upper bound on the degree sum after each corner substitution. For \(r\) equations that are parity sums of arbitrary functions of individual rows, the substituted equations each have degree at most one in \(h\): each row function depends on a single binary variable \(h_i\) after the substitution. Then the bound applies with \(r\) in place of \(D\), irrespective of the degrees of the original row functions. These conclusions treat equation-defined odd restrictions. They do not impose such a representation on a real polynomial threshold.

## An independent-row obstruction to matching all player views

Let \(\mu\) be any one-row law on the nonzero \(B\)-bit rows. Suppose another row law \(\nu\) has the same projection to every \(B-1\) columns and has \(\nu(0)=c>0\). Write \(\nu_+\) for \(\nu\) conditioned to be nonzero. If \(x^{(j)}\) toggles bit \(j\), projection matching implies
\((\nu-\mu)(x^{(j)})=-(\nu-\mu)(x)\). It follows that

\[
 \nu(x)-\mu(x)=c(-1)^{|x|}
\]

for every \(x\). Let \(Q=2^{B-1}\) and let \(a\) be the \(\mu\)-mass of the even nonzero patterns. Their \(\nu_+\)-mass is \([a+c(Q-1)]/(1-c)\). Therefore

\[
 \operatorname{TV}(\mu,\nu_+)\ge \frac{c(Q-1+a)}{1-c},
 \qquad
 D_{\rm KL}(\mu\|\nu_+)\ge 2c^2(Q-1)^2.
\]

The second inequality is Pinsker's inequality with natural logarithms. For uniform nonzero \(\mu\), the order \(c^2Q^2\) is achieved when \(c(2Q-1)\le 1/2\): apply the elementary logarithm expansion with quadratic remainder to
\[
D_{\rm KL}(\mu\|\nu_+)
=\log(1-c)-\frac{Q-1}{2Q-1}\log(1+c(2Q-1))
-\frac{Q}{2Q-1}\log(1-c(2Q-1)).
\]

For an independent-row tilt, the negative law's all-nonzero probability is \((1-c)^m\), while the relative entropy cost of comparing its conditional positive law against the original product law is \(mD_{\rm KL}(\mu\|\nu_+)\). A route requiring this cost to be \(O(mc)\) can therefore use only \(c=O(1/Q^2)\). This is a quantitative restriction on that change-of-measure strategy, not a lower bound on the capacity of other NOF arguments.

Global coupling can avoid this entropy restriction. For example let \(\mu\) be the uniform odd-row law, let \(\eta\) be the uniform even-row law, and set \(b=(1-1/Q)^m\). The global mixture \(b\,\mu^{\otimes m}+(1-b)\,\eta^{\otimes m}\) still matches every player view of \(\mu^{\otimes m}\). It has all-nonzero probability \(b(2-b)\), and its conditional positive law dominates \(\mu^{\otimes m}/(2-b)\), so the relative entropy cost is at most \(\log 2\). This mixture alone supplies no density bound: the even component only tests the single corner direction \(h=\mathbf1\), and a density-\(1/2\) set specified by one first-column cell avoids that direction. A sharper distributional argument must use more than that one-direction test.
