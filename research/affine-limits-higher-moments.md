# Higher-moment approximation and simultaneous affine limits

For fixed real \(p\ge 2\), put
\[
 \theta_p=\arccos((p-2)/p),\qquad a_p=\frac{\pi}{2\theta_p}.
\]
For every width-\(k\) CNF \(F\) on independent uniform Boolean coordinates, every integer \(d\ge 0\), and \(k\ge 1\), there is a real Walsh polynomial \(P\) of degree at most \(d\) with
\[
 \|F-P\|_p\le 2\exp\left[-c_1\theta_p(d+1)
                \left(\frac{c_2}{k p^2}\right)^{a_p}\right]
\]
for absolute constants \(c_1,c_2>0\). For fixed \(p\) this is \(2\exp(-c_p(d+1)/k^{a_p})\). The estimate is uniform in the input dimension and the number of clauses. It is a best-approximation estimate in \(L^p\).

## Proof

Write \(T_z F=\sum_S z^{|S|}\widehat F(S)\chi_S\) for complex \(z\). Pick a random free coordinate set \(I\) with each coordinate included independently with probability \(\tau\). For an input \(x\), let \(F_{x_{I^c}}\) fix the other coordinates to \(x_{I^c}\). For all complex \(v\),
\[
 T_{1+\tau(v-1)}F(x)=\mathbb E_I\big[T_v(F_{x_{I^c}})(x_I)\big].
\]
For a monomial on \(S\), the multiplier on the right is the expectation of \(v^{|S\cap I|}\), which is \((1+\tau(v-1))^{|S|}\).

Let \(D\) be the Walsh degree of \(F_{x_{I^c}}\), using \(D=0\) for a constant. Under uniform \(x\), Håstad's switching lemma bounds \(\Pr[D\ge j]\le (Ck\tau)^j\) for \(j\ge 1\), since decision-tree depth bounds Walsh degree. Fix \(\tau=b/k\le1/2\) with absolute \(b\) small enough that \(\mathbb E 2^D\le2\). [Håstad's switching lemma](https://doi.org/10.1145/12130.12132)

At any fixed restriction and point, \(R(v)=T_v(F_{x_{I^c}})(x_I)\) is a polynomial of degree at most \(D\) and is bounded in magnitude by one on \([-1,1]\). Real noise on this interval is an average, including at negative parameters. For complex \(v=(\zeta+\zeta^{-1})/2\), choose a root with \(|\zeta|\ge 1\). The function \(\zeta^{-D}R((\zeta+\zeta^{-1})/2)\) is holomorphic on the exterior disk including infinity, and has modulus at most one on its boundary. Therefore \(|R(v)|\le |\zeta|^D\). If \(|v-1|\le\eta\le1\), then \(|\zeta|\le |v|+\sqrt{|v^2-1|}\le1+3\sqrt\eta\). Choose \(\eta=b'/p^2\) with absolute \(b'\) small enough that \((1+3\sqrt\eta)^p\le2\). Jensen's inequality in the random restriction identity now gives \(\|T_{1+\tau(v-1)}F\|_p^p\le\mathbb E 2^D\le2\) on this disk. In particular \(\|T_zF\|_p\le2\) for \(|z-1|\le \tau\eta\).

The diagonal complex hypercontractivity theorem gives \(\|T_zF\|_p\le1\) whenever
\[
 (p-2)|1-z^2|\le p(1-|z|^2).
\]
For \(z=(1-w)/(1+w)\) this condition holds throughout the open sector \(|\arg w|<\theta_p\). In this region \(1-z^2=4w/(1+w)^2\) and \(1-|z|^2=4\operatorname{Re}w/|1+w|^2\). [Ivanisvili–Nazarov, diagonal complex hypercontractivity](https://doi.org/10.1093/imrn/rnaa363)

Take any real \(G\in L^{p/(p-1)}\) of norm at most one that annihilates Walsh polynomials of degree at most \(d\). The scalar analytic function
\[
 H(w)=\mathbb E\big[G\,T_{(1-w)/(1+w)}F\big]
\]
has a zero of order at least \(d+1\) at \(w=1\), because \(T_z\) multiplies degree \(j\) by \(z^j\). It has modulus at most one on the open sector. The conformal map \(u=(1-w^{a_p})/(1+w^{a_p})\) sends that sector to the disk and sends \(w=1\) to zero. Schwarz's lemma with the multiplicity gives \(|H(w)|\le |u|^{d+1}\).

Set \(r_0=\tau\eta/4\). On \(|w|=r_0\) we have \(|(1-w)/(1+w)-1|\le \tau\eta\), hence \(|H(w)|\le2\). On the arc \(|\arg w|\le\theta_p/2\), we also have \(\operatorname{Re}(w^{a_p})\ge r_0^{a_p}/\sqrt{2}\). The identity
\[
 1-|u|^2=\frac{4\operatorname{Re}(w^{a_p})}{|1+w^{a_p}|^2}
\]
therefore gives \(\log|H(w)|\le -c(d+1)r_0^{a_p}\) on this arc. Its fraction of the circle is \(\theta_p/(2\pi)\). The subharmonic mean inequality gives \(|H(0)|\le 2\exp(-c_1\theta_p(d+1)r_0^{a_p})\). Since \(H(0)=\mathbb E[GF]\), the dual characterization of distance to a subspace in finite-dimensional \(L^p\) proves the estimate. If \(H\) is identically zero the bound is immediate.

## Consequences for affine coordinates

Fix \(g,C\ge 1\). Put \(p=\max(2,g)\) and \(a=a_p\). Let \(L_j:\mathbb F_2^{2n}\to\mathbb F_2^{M_j}\) be at most \(g\) affine maps with \(M_j\le Cn\). Their affine images have codimensions at most \(r\) in their respective output cubes. There is a constant \(c_{g,C}>0\) such that the following holds. For every \(X\subseteq\{q=b\}\) of ambient density \(\alpha>0\), where \(q(x,y)=x\cdot y\), if
\[
 r+\log_2(8g/\alpha)\le c_{g,C}n/k^a,
\]
then the common \(k\)-limits of \(X\) in the \(L_j\) outside the label \(b\) have ambient measure at least \(\alpha/4\). A limit in \(L_j\) matches the projection of some point of \(X\) on every set of at most \(k\) coordinates, with the witness point allowed to depend on that set. The same result holds for any target sign with maximum Walsh coefficient at most \(2^{-\beta n}\) for fixed \(\beta>0\), with constants also depending on \(\beta\).

For each \(j\), the complete width-\(k\) CNF \(F_j\) forbids the patterns absent from \(L_j(X)\). Approximate each \(F_j\) at degree \(d=\lfloor\gamma_{g,C} n\rfloor\) using the theorem above. Let the resulting polynomials be \(P_j\), and write \(f_j=F_j\circ L_j\), \(p_j=P_j\circ L_j\). By equal fiber sizes, pullback raises the \(L^p\) error by at most \(2^{r/p}\). Thus
\[
 \|f_j-p_j\|_p\le \varepsilon=2^{r/p+1}\exp(-c_p(d+1)/k^a),
 \qquad \|p_j\|_p\le1+\varepsilon.
\]
Telescoping and Hölder's inequality give
\[
 \left\|\prod_j f_j-\prod_j p_j\right\|_1\le(1+\varepsilon)^g-1.
\]
When \(p>g\), apply Hölder with an additional constant factor. This estimate needs no independence between the pullbacks.

The independent-coordinate polynomial \(P_j\) has \(\|P_j\|_2\le\|P_j\|_p\le 1+2\exp(-c_p(d+1)/k^a)\). Its Fourier coefficient sum is at most this bound times \((\sum_{i=0}^d\binom{M_j}{i})^{1/2}\). The entropy bound makes the product of the support factors at most \(2^{n/4}\) by choosing \(\gamma_{g,C}\) small enough. Affine pullback preserves or decreases each coefficient sum, and multiplication is submultiplicative for the coefficient sum. Since \(h=(-1)^q\) has all Fourier coefficients of magnitude \(2^{-n}\), the signed expectation of \(\prod_j p_j\) is at most \(3^g 2^{-3n/4}\) in magnitude. These two errors together are at most \(\alpha/2\) under the hypothesis, after decreasing \(c_{g,C}\). The common-limit set contains \(X\), so its measure outside the label is at least \(\alpha/4\).

An exact OR of ANDs of at most \(g\) such affine-coordinate CNFs per branch consequently requires gate count \(S\) satisfying
\[
 (\log_2(2S))^a\big(r+\log_2(2S)\big)=\Omega_{g,C}(n).
\]
Indeed, some of its \(t\le S\) branches has density \(\alpha\ge 1/(4t)\) inside the required label. Use \(k=\lceil\log_2(32St)\rceil\). A common limit can only fail a clause whose failure cell has rank greater than \(k\). A lower-rank failure cell is decided by a spanning set of at most \(k\) of the clause's own probes, and the branch has no point in that cell. The union of higher-rank failure cells in the branch has density at most \(S2^{-k}<\alpha/4\), even with shared gates. This contradicts exactness whenever the hypothesis of the common-limit estimate holds. For independent bases the bound becomes \(S\ge \exp(\Omega_g(n^{1/(1+a)}))\). The exponent is \(1/2\) for \(g=2\), approximately \(0.439\) for \(g=3\), and \(0.4\) for \(g=4\). For \(g=2\) the limit result has the quantifier order of Problem 20. [Riazanov–Sofronova–Sokolov, Problem 20](https://doi.org/10.4230/LIPIcs.ITCS.2026.112)

## A growing number of maps

For each fixed \(C,K\), polynomial size \(S\le n^K\) is impossible for all sufficiently large \(n\) when each map has at most \(Cn\) ports and deficiency \(r\le\sqrt n\), and each branch uses at most \(g\le c_0(\log n/\log\log n)^2\) maps for a sufficiently small absolute \(c_0>0\). The maps may differ from branch to branch.

Take \(k=\lceil\log_2(32St)\rceil=O_K(\log n)\), \(p=\max(2,g)\), and \(d=\lfloor c_3 n/(g\log n)\rfloor\) with small absolute \(c_3>0\). A support bound \(\sum_{i\le d}\binom{M_j}{i}\le(M_j+1)^d\) makes the product of the square roots of support sizes at most \(2^{n/4}\). The norm bound contributes at most \(3^g=\exp(o(n))\). The signed expectation of the polynomial product is therefore \(\exp(-\Omega(n))\).

Since \(1-\cos\theta_p=2/p\), we have \(\theta_p\ge2/\sqrt p\) and \(a_p\le(\pi/4)\sqrt p\). Also \(\log(kp^2/c_2)\le 5\log\log n+O_K(1)\). With \(c_0\) small enough, \((c_2/(kp^2))^{a_p}\ge n^{-1/4}\). The approximation exponent is at least a constant times \(n^{3/4}/(g^{3/2}\log n)\) and thus exceeds \(n^{2/3}\) for sufficiently large \(n\). The pullback factor \(2^{r/p}\) and the telescoping sum over \(g\) factors still give error \(\exp(-\Omega(n^{2/3}))\). Both errors are smaller than \(\alpha/2\) for the selected branch of density \(\alpha\ge1/(4t)\). The same common-limit mass and high-rank failure-cell argument rules out the circuit.

## Other constant-depth factors

The local noise argument uses only an exponential tail for the degree of random restrictions. For size-\(s\), depth-\(\Delta\) ordinary \(\mathsf{AC}^0\) factors, Tal's restriction bound supplies the same tail with \(k\) replaced by \((\log(2s))^{\Delta-1}\). Repeating the approximation and product argument for full-rank maps bounds one-sided branch density by \(O_g(\exp(-c_{g,\Delta}n/(\log(2s))^{(\Delta-1)a}))\). Thus the exact OR of such products requires total size \(\exp(\Omega_{g,\Delta}(n^{1/(1+(\Delta-1)a)}))\), with fixed \(g,\Delta\). [Tal, Theorem 37(1)](https://doi.org/10.4230/LIPIcs.CCC.2017.15)
