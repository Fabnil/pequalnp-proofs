# Rank conditions on circuits of negated affine flats

Write \(q(x,y)=x\cdot y\) over \(\mathbb F_2\) on \(2n\) inputs, and \(h=(-1)^q\). All densities refer to the uniform Boolean cube unless a restriction is stated. A term \(T\) accepts exactly when none of its affine failure flats \(E_i\) contains the input. A circuit is an OR of such terms and can share failure gates. Write each nonempty \(E_i\) as the solution set of a consistent affine system with covector span \(W_i\) of rank \(r_i\). Empty failures can be dropped. For an index set \(J\), put \(W_J=\sum_{i\in J}W_i\) and \(E_J=\bigcap_{i\in J}E_i\). A consistent intersection has \(\mu(E_J)=2^{-\operatorname{rank} W_J}\).

## The rank profile of factorial moments

Let \(s\) be the number of failure identities used by a term and \(K(z)=\sum_i1_{E_i}(z)\). For an integer \(j\ge1\), define

\[
 M_j=\sum_{\substack{|J|=j\\E_J\ne\varnothing}}2^{-\operatorname{rank}W_J}
     =\mathbb E\binom Kj .
\]

For any sign \(h\) with \(|\mathbb E[h1_{E_J}]|\le\delta\) for all \(J\), including the empty index set,

\[
 \big|\mathbb E[hT]\big|
 \le M_j+\delta\sum_{a=0}^{j-1}\binom sa .
 \tag{1}
\]

The finite identity behind (1) is

\[
 \left|1_{K=0}-\sum_{a=0}^{j-1}(-1)^a\binom Ka\right|\le\binom Kj .
\]

For \(K=0\) both sides are zero after the subtraction. For \(K\ge1\) the partial sum is \((-1)^{j-1}\binom{K-1}{j-1}\). Pascal's identity shows that its magnitude is at most \(\binom Kj\), with the two expressions zero when \(j>K\). Expand \(\binom Ka\) as a sum of the \(a\)-fold failure intersections and take expectations. The pointwise identity, expansion and resulting finite signed inequality are checked in Lean. Approximate inclusion–exclusion is a known tool in circuit lower bounds, and the use here is to turn its truncation error into an explicit condition on the ranks of consistent intersections. [Lean proof](AffineRankBonferroni.lean) · [Linial and Nisan](https://doi.org/10.1007/BF02128670) · [Cheraghchi et al., Appendix B](https://users.cis.fiu.edu/~nxie/papers/CGJWX16.pdf)

Put \(\lambda=\sum_i2^{-r_i}\) and let \(\Delta_j\) be the largest deficit \(\sum_{i\in J}r_i-\operatorname{rank}W_J\) among consistent \(j\)-sets, with zero as a harmless convention if no such set exists. Then

\[
 M_j\le 2^{\Delta_j}\frac{\lambda^j}{j!}
 \tag{2}
\]

because the elementary symmetric sum in the individual masses is at most \(\lambda^j/j!\). If a term of density \(\alpha>0\) lies inside one fiber of \(q\), its absolute signed correlation equals \(\alpha\). Each affine intersection has signed correlation at most \(2^{-n}\), from the flat Walsh spectrum. Whenever the discrepancy term in (1) is at most \(\alpha/2\), there is a consistent \(j\)-set and

\[
 \Delta_j\ge \log_2(j!/\lambda^j)+\log_2(\alpha/2).
 \tag{3}
\]

Also some consistent \(j\)-set has joint rank at most \(\log_2\binom sj+\log_2(2/\alpha)\). In particular, for a polynomial-size term of inverse-polynomial density, one can take \(j=\lfloor c n/\log_2(s+1)\rfloor\) with small absolute \(c>0\), provided \(j\ge1\). With \(\lambda=O(1)\), (3) demands a deficit of order \(j\log j\). Conversely, if \(s=n^{O(1)}\), \(\lambda\le j n^{-\epsilon}\), and \(\Delta_j\le(\epsilon/2)j\log_2 n\), then (1)–(2) give correlation \(\exp(-\Omega_\epsilon(n))\) when \(j=\Theta(n/\log n)\) and the discrepancy term is exponentially small.

The argument holds on an affine restriction of codimension \(u\), with ranks taken relative to that restriction and discrepancy parameter \(2^{-n+u}\). Indeed each restricted moment divides an ambient affine intersection mass by the slice density \(2^{-u}\). This permits conditioning on a common family of up to \(n/4\) affine equations, while measuring how much rank the remaining clauses lose jointly in the quotient.

## Two explicit rank profiles

**An overcomplete dictionary with ubiquitous pairwise overlaps.** Choose \(\ell=\lceil3\log_2(n+1)\rceil\), write \(L=\mathbb F_{2^\ell}\), and put \(k=\lfloor2n/\ell\rfloor\). Identify \(L^k\) with a binary covector subspace of dimension \(k\ell\) in the raw space. For each \(c\in L\) let \(v_c=(1,c,\ldots,c^{k-1})\). Any at most \(k\) distinct such vectors are field-linearly independent by the Vandermonde determinant.

Put \(s=2^{\ell-1}\) vertices on a cycle, and choose distinct field labels \(a_i\) for its vertices and \(c_i\) for its edges, with edge \(c_i\) joining \(i\) and \(i+1\). Use the failure normal space

\[
 W_i=L v_{a_i}+\mathbb F_2 v_{c_{i-1}}+\mathbb F_2 v_{c_i}
\]

and failure flat \(E_i=W_i^\perp\), where this annihilator uses covector evaluation. Each rank is \(\ell+2\), so \(\lambda=1/8\). Every adjacent pair has a shared normal. The requirement that every pair have direct-sum span fails. For any \(j\le k/3\), the at most \(3j\) relevant field lines are independent, and the dimension loss equals the number of cycle edges whose two endpoints were chosen. Thus \(\Delta_j\le j\). At \(j=\lfloor k/8\rfloor\) equations (1)–(2) give exponentially small correlation with \(h\). The construction works with arbitrary right-hand sides, because only consistent sets enter (2). For the displayed homogeneous cells the term passes with density at least \(7/8\). This is a redundant dictionary with no requirement of disjoint span between all small selections.

**Disjoint-span ranks with large total failure mass.** Partition the \(n\) inner-product pairs into \(b\) blocks of length \(r=\Theta(\log n)\), taking lengths within one of each other. On a block, the failures of a term requiring block inner product zero can be taken as

\[
 E_a=\{(x,y): x=a,\ a\cdot y=1\},\qquad a\ne0.
\]

The flats from a given block are mutually disjoint. A consistent intersection takes at most one from each block and has rank equal to the sum of the individual ranks. Thus every \(\Delta_j=0\) on nonempty consistent levels. Across blocks there are polynomially many distinct clauses, but \(\lambda=\sum_{\mathrm{blocks}}(1-2^{-r_{\mathrm{block}}})/2=\Theta(b)\). Their term lies inside \(q^{-1}(0)\) and has density \(\prod_{\mathrm{blocks}}(1+2^{-r_{\mathrm{block}}})/2=2^{-\Theta(n/\log n)}\). Small rank deficit alone cannot yield an exponentially small bound \(2^{-\Omega(n)}\) for all polynomial-size terms. This example accounts for the \(\lambda\) requirement in (2).

## Pointwise overlap and coisotropic rejection certificates

There is a further restriction on dense one-sided terms even when high factorial moments are present. Let \(K_*=\max_z K(z)\) and assume \(K_*>0\). Approximate \(1_{K=0}\) on \(0,\ldots,K_*\) to error \(\alpha/2\) by a polynomial in \(K/K_*\) of degree \(O(\sqrt{K_*\log(2/\alpha)})\), capped at \(K_*\). Bounded interpolation nodes on the grid give coefficient sum \(\exp(O(d))\) for a degree-\(d\) approximant. The signed moments of \(K/K_*\) are bounded by \(2^{-n}(s/K_*)^a\) in degree \(a\). It follows that

\[
 n\le \log_2(2/\alpha)+
 O\!\left(\sqrt{K_*\log(2/\alpha)}\,[1+\log(s/K_*)]\right).
 \tag{4}
\]

For polynomial \(s,1/\alpha\), some point therefore lies in \(\Omega(n^2/\log^3 n)\) clause failures of the term. Existence of a common point for all its failures is compatible with the general problem. To see the limit, carry a one-sided example on input \(z\) to input \((z,u,v)\), replace an affine system \(A_i z=b_i\) by \(A_i z=b_i u\), and require \(u=v=1\). Then every failure flat, including the two unary failures, contains the origin. The term retains one fourth of its density and its accepted sign flips for the enlarged inner product \(q(z)+uv\). [de Wolf, small-error degree of OR](https://arxiv.org/abs/0802.1816) · [Normalized interpolation](affine-depth-four-lower-bound.md)

For the **whole exact OR**, let \(z\) be any rejected input. Pick one failed clause from each top term. Repeated picks of a clause count once. Their intersection is a nonempty affine flat containing \(z\), inside the rejecting fiber of \(q\). The polar form \(B(v,w)=q(v+w)+q(v)+q(w)\) is nondegenerate, and the direction space of a constant flat for \(q\) is totally isotropic by polarization. Therefore the picked normal span is coisotropic after identifying covectors via \(B\), and has rank at least \(n\). In particular the set of **all distinct failed clause gates at this one input** also has normal span of rank at least \(n\). Thus for \(s\) distinct clause gates,

\[
 n\le\sum_{i:z\in E_i}r_i\quad\text{at every rejected input},\qquad
 \sum_{i=1}^s r_i2^{-r_i}\ge n/4 .
 \tag{5}
\]

For the averaged inequality, the rejecting fiber has density at least \(1/4\), and each \(E_i\) has density \(2^{-r_i}\). If every nontrivial failure gate has rank at least \(R\ge2\), then \(s\ge n2^R/(4R)\), since \(r2^{-r}\) decreases for integer \(r\ge2\). In particular minimum rank \((2+\epsilon)\log_2 n\) forces \(\Omega(n^{3+\epsilon}/\log n)\) distinct clause gates even with sharing. This addresses a high-rank regime of the exact model. It leaves mixed-rank circuits free to spend their pointwise rank budget on lower-rank failures.

There is a dual local condition on one-sided terms. At any point accepted by a term, pick one violated affine equation from each of its failure systems and impose those equations' values at the chosen point. The resulting flat stays inside the term, so every such transversal of normals has coisotropic span and rank at least \(n\). This condition is useful together with (3) and (5): high-rank overlaps in accepting terms and large rank certificates on rejected inputs are required for different reasons.

## The cubic discrepancy example on a short uniform source

The abstract cubic example at parameter \(m\) has \(s=8m^3\) events, an exactly balanced sign, signed intersection masses at most \(2^{-m}\), and an exact OR of terms of size \(O(m^3)\). Its uniform source can be reduced to \(2m+O(\log m)\) bits while preserving those properties up to a constant in discrepancy.

Take \(M\) independent samples from each of the two conditional event laws, with \(M\) a power of two at least \(C(s+1)2^{2m}\). For each intersection and each sign, Hoeffding's inequality bounds the probability of error greater than \(2^{-m}\) in the empirical conditional probability by \(2\exp(-2M2^{-2m})\). A union bound over both signs and at most \(2^s\) intersections gives a sample for which all estimates hold. One uniform bit chooses the sign and \(\log_2 M\) uniform bits choose one of its samples. Balance and the circuit identity hold exactly, since each selected event vector obeys the original identity. Signed intersection masses are at most \(2^{1-m}\). This construction preserves the discrepancy guarantee directly, which requires fewer samples than approximating the whole event-vector law in total variation. It leaves the affine realization problem open. [Original cubic construction](../modular-clause-progress/intersection-cubic-barrier.md) · [Hoeffding's finite-sample bound](https://doi.org/10.1080/01621459.1963.10500830)

The rank-moment estimates give an exponential bound for rank-spread terms and a supercubic bound when all failure ranks are high. They leave the unrestricted range of ranks and dependencies open.
