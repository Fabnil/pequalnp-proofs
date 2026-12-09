# Deterministic binary exact padding at square-root rank

Fix a finite field \(F=\mathbb F_q\) of characteristic \(p_0\). Let \(R_s\) denote Hamming distance to rank at most \(s\) over \(F\). For all sufficiently large \(m\), every binary \(m\)-by-\(m\) input \(A\) and every integer \(d_0\in[0,m^2]\) admit a deterministic polynomial-time construction of a binary matrix \(C\) of power-of-two order \(N=\Theta_q(m^2)\), with target rank \(r=\Theta_q(\sqrt N)=\Theta_q(m)\), satisfying
\[
R_r(C)=D+R_1(A)-d_0.
\tag{1}
\]
Here \(D\) is either of the two Desk thresholds below, and \(1\le t\le c_q\sqrt{\log r}\) is any admissible integer, for a sufficiently small constant \(c_q>0\). The thresholds are
\[
\begin{aligned}
D_+&=\min\left(\left\lfloor\frac{N(N-r)}4\right\rfloor,
       \left\lfloor\frac{Nt(N-r)}{2(r+1)}\right\rfloor\right),\\
D_-&=\left\lfloor\frac N2\min\left(\left\lfloor\frac{N-r}2\right\rfloor,
               \left\lfloor\frac{t(N-r)}{r+1}\right\rfloor\right)\right\rfloor.
\end{aligned}
\]
Admissibility means \(r+1\le N\) and \(2r4^t\le N\). In particular \(t=1\) is covered. The construction below is for each fixed field. It gives the same code anchor in a prime field and its fixed extensions, with the size constants for the gain bound allowed to depend on \(q\).

## A square binary anchor with distance in both factor spaces

Put \(e=p_0-1\), and let \(\ell\) be the smallest positive integer such that
\[
h=\binom{\ell+e-1}{e}\ge m.
\]
Set \(r=h+1\). Then \(h=\Theta_q(m)\). We use \(\ell\) distinct nonnegative integers \(w_1,\ldots,w_\ell\), each \(O_q(\ell^e)\), such that the sum of any multiset of exactly \(e\) of these integers determines that multiset. For \(e=1\) take \(w_j=j\). For \(e\ge2\), choose a power of two \(Q'\in[\ell,2\ell]\) and a generator \(\theta\) of \(\mathbb F_{(Q')^e}^{\times}\). For \(\ell\) distinct \(a_j\in\mathbb F_{Q'}\), let \(w_j\in[0,(Q')^e-2]\) be the exponent such that \(\theta^{w_j}=\theta+a_j\). The element \(\theta\) has degree \(e\) over \(\mathbb F_{Q'}\), because an element in a proper subfield has strictly smaller order. If two exponent multisets have equal sums, the associated monic products of \(X+a_j\) agree at \(\theta\). Their difference has degree less than \(e\), so the products agree as polynomials and the multisets coincide. This is the Bose–Chowla construction for these parameters. Enumerating the multiplicative group and its powers takes polynomial time in \(\ell\) at fixed \(e\).

Take \(Q\) to be the least power of \(p_0\) at least \(\max(4e\max_j w_j,4r)\). Let \(K=\mathbb F_Q\), with trace \(\operatorname{Tr}:K\to\mathbb F_{p_0}\), and write
\[
u_j(x,y)=\operatorname{Tr}(y x^{w_j}),\qquad (x,y)\in K^2.
\]
The evaluation matrix \(E\) has a row for each pair \((x,y)\) and a column for each monomial of total degree exactly \(e\) in the \(\ell\) variables \(u_j\). Thus \(E\) has \(M=Q^2=\Theta_q(r^2)\) rows and \(h\) columns.

Any nonzero homogeneous polynomial \(f\) of degree \(e\) over \(\mathbb F_{p_0}\) evaluates to a word of Hamming weight at least \(M/(2p_0)\). To prove this, view \(f(u(x,y))\) as a polynomial over \(K\) in \(y\). Its coefficient of \(y^e\) is exactly \(f(x^{w_1},\ldots,x^{w_\ell})\). Indeed each trace has exponents \(1,p_0,\ldots,Q/p_0\) in \(y\), and the only way to obtain exponent \(e\) from \(e\) factors is to take the linear term of every factor. Distinct monomials yield distinct exponents in this coefficient by the multiset-sum property. The coefficient is therefore a nonzero polynomial in \(x\) of degree at most \(e\max_jw_j\le Q/4\). For at least \(Q/2\) choices of \(x\), the polynomial in \(y\) is nonzero and has degree at most \(eQ/p_0=Q-Q/p_0\). Each such polynomial has at least \(Q/p_0\) nonzero evaluations.

Use the square binary anchor
\[
J_{(x,y),(x',y')}=[\,u(x,y)\cdot u(x',y')\ne0\,]
                 =(u(x,y)\cdot u(x',y'))^{p_0-1}.
\]
The power is evaluated in \(\mathbb F_{p_0}\). Its expansion gives \(J=E\Gamma E^{\mathsf T}\), where \(\Gamma\) is diagonal with the multinomial coefficients of degree \(e\). These coefficients are all nonzero modulo \(p_0\) because every factorial involved is at most \((p_0-1)!\) and is invertible. The distance proof makes \(E\) injective, so \(J\) has rank exactly \(h\), and its row and column spaces both have minimum nonzero weight at least \(\delta M\), with \(\delta=1/(2p_0)\). This rank and distance bound holds over \(F\). Rank is invariant under field extension. For distance, expand any nonzero combination over \(F\) into coefficients in a basis of \(F\) over \(\mathbb F_{p_0}\). Some prime-field component is nonzero and its support is contained in the extension-field word's support.

All auxiliary fields can be constructed deterministically by searching for irreducible polynomials and testing divisibility by monic polynomials of degree at most half the candidate degree. Their orders are polynomial in \(m\) for fixed characteristic, so this elementary search suffices. The binary values of \(J\) are generated in polynomial time by evaluation and the indicated inner products.

## A sparse incidence pad at the exact integer weight

Choose the even integer \(L=4(m+\lceil M/r\rceil+1)\). Form the binary payload \(B_0\) of order \(m+L\) whose sign matrix is
\[
2B_0-\mathbf1=
\begin{pmatrix}2A-\mathbf1 & \mathbf1_m z^{\mathsf T}\\
z\mathbf1_m^{\mathsf T}& J_L\end{pmatrix},
\]
where \(z\in\{-1,1\}^L\) is balanced and \(J_L\) is all ones. Write \(\sigma(B)\) for the maximum rectangle sum of the signs \(2B-1\), including the empty rectangle. Over any field, replacing the entries of a rank-one binary-target prediction by the ones on its support rectangle can only improve agreement. Thus \(R_1(B)=\operatorname{wt}(B)-\sigma(B)\). In a maximizing rectangle for \(B_0\), at least one direction has more than \(m\) selected anchor lines, since the score otherwise is at most \(4m^2<L^2\). Inserting each missing anchor line in the opposite direction then raises the score, after which the first direction also fills. With both anchor sides full the balanced borders have score zero, and hence
\[
\sigma(B_0)=L^2+\sigma(A),\qquad R_1(B_0)=mL+R_1(A).
\tag{2}
\]

Take \(N\) to be the least power of two at least \(4(M+m+L)\), set \(n_P=N-M-m-L\), and use a pad \(P\) of order \(n_P\) and exact weight \(K_0=D-mL-d_0\). For the stated range of \(t\) and large \(m\), \(2t\le r+1\). The second terms in both threshold minima therefore apply and satisfy
\[
\frac{N^2t}{8r}-\frac N2-1\le D_-\le D_+\le\frac{N^2t}{2r}.
\]
Since \(mL+d_0=O_q(M)\), we have \(K_0>0\) for all sufficiently large \(m\).

Let \(S\) be the largest power of two at most \(r/t\) and put \(J_0=\lceil n_P/S^2\rceil=O_q(t^2)\). Work in \(\mathbb F_S\) and choose \(J_0\) different quadratic coefficients \(c\), possible because \(J_0\le S\) in the stated range. Use one row for each polynomial \(x\mapsto a x+b+c x^2\) and \(J_0\) copies of each column point \((x,y)\). The entry is one when the point satisfies the equation. This square of order \(J_0S^2\) has each row and column of degree \(J_0 S\). Distinct rows intersect on at most \(2J_0\) nonzero columns, by the quadratic root bound. Retain any \(n_P\) rows, followed by the \(n_P\) columns of largest retained degree. Regularity ensures that at least \(n_P^2/S\) ones remain. Since \(n_P\ge3N/4\) and \(S\le r/t\), this is at least \(9N^2t/(16r)>D\). Trim any excess ones by deterministic coordinate order to obtain exact weight \(K_0\). The pad has row and column degree at most \(\Delta=J_0 S=O_q(rt)\) and pairwise row intersection at most \(\Lambda=2J_0=O_q(t^2)\).

## A uniform gain bound from short signed dependencies

For a predicted row, call its support score the number of nonzero predictions on target ones minus the number of nonzero predictions on target zeros. Its actual gain compared to zero is at most this score, including for nonbinary symbols over \(F\). Consider any nontrivial linear dependence of \(b\) predicted rows with nonzero coefficients. In any column with exactly one true-positive prediction among them, its contribution can only cancel if there is at least one false-positive prediction. Such a column gives nonpositive total support score. A column with \(j\ge2\) true positives contributes at most \(j\le2\binom j2\). Summing over columns gives total support score at most twice the sum of pairwise intersections of the corresponding target supports, hence at most \(\Lambda b(b-1)\).

Put \(k=\lceil4r\log q/\log r\rceil\). The predicted rows with score strictly greater than \(\Lambda(2k-1)\) have no nontrivial dependence involving at most \(2k\) of them. If there are \(z\) such rows, distinct \(k\)-subsets of them have distinct sums. Subtracting colliding sums would give a dependence on their nonempty symmetric difference, with coefficients \(1,-1\) that are nonzero even in characteristic two. The sums lie in a space of size at most \(q^r\). For \(z\ge k\), \(\binom zk\ge(z/k)^k\), so \(z\le k q^{r/k}\). This bound also holds for \(z<k\).

Thus the gain of any rank-at-most-\(r\) predictor of the pad satisfies
\[
G\le \Delta k q^{r/k}+n_P\Lambda(2k-1)
   =O_q\!\left(\frac{r^{9/4}t}{\log r}+\frac{r^3t^2}{\log r}\right).
\tag{3}
\]
For explicit slack, take \(m\) sufficiently large that \(n_P\le16M\), \(J_0\le2n_P/S^2\), and \(k\le5r\log q/\log r\). The first holds since \(m+L=o(M)\), and the second since \(n_P/S^2\ge1\). Then \(\Delta\le4n_Pt/r\) and \(\Lambda\le16 n_Pt^2/r^2\), so the second summand in (3) is at most \(40960M^2t^2\log q/(r\log r)\). With \(c_q=\delta/(10^4\sqrt{\log(2q)})\) this is less than \(\delta^2 M^2/(256r)\). The first summand is \(o(M^2/r)\) uniformly in the stated range, by \(M\ge16r^2\). Thus \(G\le\delta^2 M^2/(128r)\) for large \(m\), and also \(R_1(B_0)\le mL+m^2=O_q(M)\le\delta^2 M^2/(128r)\).

## Reducing the cheap payload rows to rank one

Output \(C=\operatorname{diag}(J,B_0,P)\). The exact anchor, a nearest rank-one prediction for \(B_0\), and zero on the pad use rank at most \(h+1=r\). Hence \(R_r(C)\le R_1(B_0)+K_0\). Fix an optimum \(Y\) and let \(E_J\) be its error on the anchor square. Comparing with this upper bound and using (3),
\[
E_J\le R_1(B_0)+G\le\frac{\delta^2 M^2}{64r}.
\]
Discard anchor rows having more than \(\delta M/(8r)\) anchor errors. At most \(\delta M/8\) rows are discarded. The remaining rows of the target anchor still span its row space, since a rank drop on deletion of fewer than \(\delta M\) rows would give a nonzero column-space word supported on those deleted positions. Choose \(h\) independent remaining target rows. The corresponding predicted rows span a space \(W\) of dimension \(h\), and every nonzero combination of them has anchor-column weight at least \(7\delta M/8\). In fact the target combination has weight at least \(\delta M\), and the union of the error supports of the selected rows has size at most \(h\delta M/(8r)\le\delta M/8\).

Call a payload row cheap if its prediction has fewer than \(\delta M/4\) nonzeros on the anchor columns. Two independent cheap rows would span a two-dimensional space meeting \(W\) nontrivially, since all predicted rows lie in a space of dimension at most \(r=h+1\). Any combination of the two cheap rows has anchor-column weight less than \(\delta M/2\), contradicting the distance bound on \(W\). Thus the span of all cheap payload rows has dimension at most one. Make the other payload rows zero in the payload columns. Their newly incurred payload errors are at most the number of target ones in each such row, bounded by \(\max(m+L,\Delta)<\delta M/4\). This cost is covered by their original errors on anchor columns, whose targets in the cross strip are all zero. Therefore the original error of \(Y\) is at least the error of a rank-at-most-one competitor on \(\operatorname{diag}(B_0,P)\).

It remains to see which block can use that one rank. In a support rectangle for \(\operatorname{diag}(B_0,P)\), let \(g_0,g_P\) be its two internal sign scores and \(u_0,v_0,u_P,v_P\) its row and column counts in the two blocks. If either score is nonpositive, the total is at most the other score or zero. Otherwise the off-diagonal cost is
\[
u_0v_P+u_Pv_0\ge2\sqrt{u_0v_0u_Pv_P}\ge2\sqrt{g_0g_P},
\]
so the total is at most \(\max(g_0,g_P)\). In particular the best score is \(\max(\sigma(B_0),\sigma(P))\).

For any choice of \(u\ge2\) pad rows the only columns worth retaining in a maximizing rectangle have more than \(u/2\) ones on those rows. Such a column contributes at least \(u(u-1)/8\) to the pairwise intersection count. The count is at most \(\Lambda u(u-1)/2\), so there are at most \(4\Lambda\) retained columns. Each score is at most \(\Delta\). The case \(u=1\) also gives score at most \(\Delta\). Thus \(\sigma(P)\le4\Lambda\Delta=O_q(rt^3)<L^2\) for large \(m\). By (2), \(\sigma(B_0)\ge L^2\). The rank-one competitor's error is therefore at least \(R_1(B_0)+K_0\), which proves (1).

## Scope and hardness

The output is binary for every fixed field, including odd characteristic. This follows from using the prime-field indicator in the anchor and binary incidence and borders everywhere else. The exact field of approximation may be any fixed extension of the chosen prime field. The constants in the gain estimate, and thus the range of \(t\), use that fixed extension's size. The construction takes polynomial time in \(m\), with \(N=\Theta_q(m^2)\) and \(r=\Theta_q(m)\). It extends the random exact-threshold construction to a deterministic interval of slowly growing \(t\), including \(t=1\). Larger admissible values of \(t\) can grow as \(\log r\), beyond the range of (3).

The exponent selection uses the [Bose–Chowla construction](https://repository.ias.ac.in/8578/). Lean checks the columnwise gain inequality for a nonzero dependence used in (3). The extension-field evaluation, cheap-row argument and exact reduction are proved in the text. [Lean](SparsePadDependence.lean) · [Axiom audit](SparsePadDependence.audit.log)

Rank-one binary approximation is NP-hard. The support rectangle representation makes the rank-one optimum on a binary input the same over every field. Applying (1) gives deterministic coNP-hardness of the exact far predicate on this growing-rank binary family for either threshold rounding. Membership in coNP follows from the rank-factorization certificate for the complementary near predicate. [Dan et al., Theorem 7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol117-mfcs2018/LIPIcs.MFCS.2018.41/LIPIcs.MFCS.2018.41.pdf) · [Randomized construction and threshold conventions](randomized-exact-padding.md)
