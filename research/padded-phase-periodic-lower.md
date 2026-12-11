# Quadratic modular lower bounds for all coprime periodic masks

Fix an integer \(q\ge 5\) coprime to six and a nonconstant sign \(G:\mathbb Z_q\to\{-1,1\}\). The target is \(G(\sum_i x_i y_i\bmod q)\) on independent uniform Boolean \(n\)-bit strings. Allow an arbitrary accepting mask at the top MOD₆ gate and arbitrary bottom weights and bias. Each bottom bit may depend on \(y\) arbitrarily and on \(x\) through a fixed tuple of additive observations whose coefficient tuples have a bounded number of distinct values. Let \(D\) be the sum of the numbers of attainable first-operand observation values and \(s\) the bottom gate count.

There are constants \(c,\gamma,C>0\), depending only on the fixed parameters, such that if \(D\le c n^2\), the uniform error is at least \(\gamma(s+2)^{-C}\) for all sufficiently large \(n\). In particular every exact circuit has \(D=\Omega(n^2)\), hence \(s=\Omega(n^2)\) for fixed-modulus observations. If the top mask has complementary rows in its binary-by-ternary residue table, the lower bound holds under a fixed positive constant error.

The proof pads by one free input bit. Constant Fourier mass of the target then contributes to phase extraction. The even products in the overlap argument remove the padding bit. The new rarity argument works over \(\mathbb Z_q\) even at composite target periods.

## A padded phase criterion

Let \(K\) be a fixed finite abelian top group, let \(B:K\to\{-1,1\}\) be a mask, and let
\[
 L_B=\sum_{\chi\ne1}|\widehat B(\chi)|,\qquad L_G=\sum_{\omega\in\mathbb Z_q}|\widehat G(\omega)|.
\]
Write \(b\) for an independent uniform Boolean bit on the first side. If \(L_G>L_B\), there exist constants \(\epsilon,c_0>0\) such that any prediction \(B(P(b,x,y))\) with uniform error at most \(\epsilon\) against \((-1)^bG(x\cdot y)\) requires \(\log|C_0|\ge c_0 n^2\), for every additive subgroup \(C_0\) of \(K^{\{0,1\}^{n+1}}\) containing the columns \(P(\cdot,y)\).

Use normalized Fourier coefficients and choose a real \(f:\mathbb Z_q\to\mathbb R\) with all Fourier coefficients of magnitude \(\alpha=1/\sqrt q\), each having the phase of the corresponding coefficient of \(G\) whenever that coefficient is nonzero. At zero coefficients choose phases compatibly with complex conjugation. This is possible since \(q\) is odd. Then \(\mathbb E f^2=1\) and \(\mathbb E Gf=\alpha L_G\) over the uniform residue. Also \(\|f\|_\infty\le\sqrt q\).

The distribution of \(x\cdot y\bmod q\) differs from uniform by \(\exp(-\Omega_q(n))\), since its Fourier coefficient at a nonzero mode is \(((3+\exp(2\pi i\omega/q))/4)^n\). The witness \((-1)^b f(x\cdot y)\) has exactly zero mean. Its correlation with \(B(P(b,x,y))\) is at least
\[
 \alpha L_G-2\|f\|_\infty\epsilon-\exp(-\Omega_q(n)).
\]
Expanding \(B\) on \(K\) eliminates its constant coefficient. If \(L_B=0\) the displayed positive correlation already contradicts the expansion. Otherwise choose \(\epsilon\) small and constants \(\alpha<\theta_0<\theta_1<1\) below the correlation bound divided by \(L_B\) for all sufficiently large \(n\). Some nontrivial character \(\chi\) then satisfies
\[
 \left|\mathbb E_{b,x,y}\overline{\chi(P(b,x,y))}(-1)^b f(x\cdot y)\right|\ge\theta_1.
\]

Take \(k=2\lfloor\beta n/2\rfloor\) for a small fixed \(\beta>0\), and an unconditioned random \(n\times k\) Boolean matrix \(Y\) with columns \(y_j\). Call \(Y\) good if all \(a\ne0\) in \((\mathbb Z_q)^k\) satisfy \(\operatorname{wt}(Ya)\ge\delta_0 n\), for a fixed \(0<\delta_0<1/2\). A row has probability at most \(1/2\) of giving zero at any fixed nonzero \(a\): condition on all but one bit whose coefficient is nonzero. The two possible sums differ. Thus the bad probability is at most \(q^k2^{-(1-H_2(\delta_0))n}\), by the binomial tail bound and the union bound. For \(Y\) good use the vector proportional to
\[
 \widetilde p_Y(b,x)=\prod_{j=1}^k (-1)^b f(x\cdot y_j)=\prod_{j=1}^k f(x\cdot y_j)
\]
and the unit vector
\[
 h_Y(b,x)=\chi\!\left(\sum_{j=1}^k e_j P(b,x,y_j)\right),
\]
where half the signs \(e_j\) are \(1\) and half are \(-1\). There are at most \(|C_0|\) different \(h_Y\). The inner products and norms use the uniform measure on \((b,x)\).

Put \(\kappa=\max_{t\ne0}|(1+\exp(2\pi i t/q))/2|<1\). Fourier expansion gives
\[
 \left|\|\widetilde p_Y\|_2^2-1\right|
 \le \|\widehat{f^2}\|_1^k\kappa^{\delta_0 n}
\]
on good \(Y\). This uses \(|\mathbb E_x e^{2\pi i x\cdot a/q}|\le\kappa^{\operatorname{wt}(a)}\) for every \(a\). The zero frequency in the expansion of \(f^2\) contributes exactly one after normalization. The expectation of the matched inner product before conditioning is
\[
 \mathbb E_{b,x}
 \left|\mathbb E_y\overline{\chi(P(b,x,y))}(-1)^b f(x\cdot y)\right|^k
 \ \ge\ \theta_1^k
\]
by independence and Jensen's inequality. Removing bad matrices costs at most \(\|f\|_\infty^k\Pr[Y\ {\rm bad}]\). For sufficiently small \(\beta\), this and the normalization error are \(o(\theta_1^k)\). Thus the unit \(p_Y=\widetilde p_Y/\|\widetilde p_Y\|_2\) have average matched inner product of real part at least \(\theta_0^k\) on uniform good matrices.

## Near matches over a composite target modulus

Choose \(\tau>0\) and \(\rho\) with \(q^\tau\alpha^2<\rho<\theta_0^2\). Choose \(\delta>0\) with \(2\delta<\delta_0\) and \(H_2(2\delta)+2\delta<1\). Fix a good \(Y\) and sample an independent unconditioned Boolean \(Z\). Call \((a,b)\) a near match if
\[
 \operatorname{wt}(Ya-Zb)\le\delta n,\qquad a,b\in(\mathbb Z_q)^k .
\]
Each \(b\) has at most one matching \(a\) by goodness and the triangle inequality. Suppose their number is greater than \(q^{\tau k}\). Under CRT, for some prime-power factor \(p^e\parallel q\), the set of matching \(b\)'s projects to more than \(p^{e\tau k}\) vectors in \((\mathbb Z_{p^e})^k\). Indeed the number of original \(b\)'s is at most the product of the projection sizes.

Organize those projected vectors by their successive base-\(p\) digits, one vector in \(\mathbb F_p^k\) at each of the \(e\) digit positions. Some prefix modulo \(p^v\), \(0\le v<e\), has more than \(p^{\tau k}\) different next digits. If every prefix had at most \(p^{\tau k}\) children, the total number of leaves would be at most \(p^{e\tau k}\). Fix a reference near match \((a_0,b_0)\) in the prefix, and select \(t=\lfloor\tau k\rfloor+1\) pairs \((a_i,b_i)\) in it with linearly independent next-digit differences \((b_i-b_0)/p^v\bmod p\). The translated set of next digits has more than \(p^{\tau k}\) vectors, so its span has dimension at least \(t\).

Outside at most \(2\delta n\) rows for each \(i\), subtracting the reference relation from the \(i\)-th relation gives
\[
 Y_j\cdot(a_i-a_0)=Z_j\cdot(b_i-b_0)\pmod {p^e}.
\]
At such a row the right side is divisible by \(p^v\). If the left side fails this requirement the event is impossible. Otherwise divide and reduce modulo \(p\). Any subset of the selected equations remaining at this row has independent coefficients over \(\mathbb F_p\). If \(r_j\) equations remain, fix the Boolean entries of \(Z_j\) outside pivot coordinates. At most one setting of the pivots satisfies the equations, so the probability is at most \(2^{-r_j}\).

For fixed tuples of pairs and mismatch sets this costs at most \(2^{-(1-2\delta)nt}\), by independence of the rows. There are at most \(q^{2k(t+1)}\) tuples of pairs and \(2^{H_2(2\delta)nt}\) choices of mismatch sets. The prime power and digit position add a constant factor. Taking \(\beta\) smaller as needed bounds the probability of more than \(q^{\tau k}\) near matches by \(\exp(-\Omega(nk))\), uniformly in \(Y\). The same holds conditional on goodness of \(Z\), since the good probability tends to one.

The rest of the overlap estimate uses the ordinary characters of \(\mathbb Z_q\). Every near match contributes at most \(\alpha^{2k}\) in the Fourier expansion of the unnormalized inner product, and the other terms in total contribute at most \(\|\hat f\|_1^{2k}\kappa^{\delta n}\). The frequencies zero in individual factors are included, as is \((a,b)=(0,0)\). With \(Z\) good and outside the rare event, normalization therefore gives \(|\langle p_Y,p_Z\rangle|\le\rho^k\) for sufficiently small \(\beta\) and all sufficiently large \(n\). The norm bound on the rare event is one. Consequently for every \(d\ge1\),
\[
 \max_Y\mathbb E_Z |\langle p_Y,p_Z\rangle|^d
 \le \rho^{kd}+\exp(-c_2nk)
\]
for a fixed \(c_2>0\). Alman's powered-overlap inequality applied with \(d=\lfloor\eta n\rfloor\) for small fixed \(\eta>0\) gives
\[
 \theta_0^{2kd}\le |C_0|\big(\rho^{kd}+\exp(-c_2nk)\big).
\]
The first term on the right divided by \(\theta_0^{2kd}\) is \(\exp(-\Omega(n^2))\) since \(\rho<\theta_0^2\). The second also has this bound by choosing \(2\eta\log(1/\theta_0)<c_2/2\). This proves the padded criterion. [Alman, Lemma 2](https://arxiv.org/html/2608.06592v1#S2.Lemmalemma2) · [Previous quadratic phase proof](quadratic-modular-phase-lower.md)

## The Fourier margin for complementary rows

On the CRT group \(\mathbb Z_2\times\mathbb Z_3\), a complementary-row sign is \((-1)^a T(c)\) for a sign \(T\) on \(\mathbb Z_3\). Its nonconstant Fourier norm is at most \(5/3\). For constant \(T\) it is one. For nonconstant \(T\) the magnitudes are \(1/3,2/3,2/3\).

For every nonconstant sign \(G\) on \(\mathbb Z_q\) with \(\gcd(q,6)=1\), one has \(\|\widehat G\|_1>5/3\). Let \(\mu_G=|\mathbb E G|\). Every nontrivial Fourier magnitude is at most \(1-\mu_G\), by writing \(G\), up to sign, as \(1-2\) times the indicator of its minority sign. If \(\mu_G>1/3\), Parseval gives the bound \(1+2\mu_G>5/3\) on the whole norm. Equality \(\mu_G=1/3\) is impossible since \(3\nmid q\).

For \(\mu_G<1/3\), each nontrivial character has odd order \(h\ge5\), and
\[
 |\widehat G(\omega)|\ \le\ \frac{1}{h\sin(\pi/(2h))}\ <\ \frac23 .
\]
To see this, condition on the character value, leaving coefficients in \([-1,1]\) multiplying the \(h\)-th roots of unity. Project onto the direction of the sum. The maximizing signs select a consecutive semicircle of roots for positive sign and its complement for negative sign. The positive set has \((h-1)/2\) or \((h+1)/2\) consecutive roots, with a boundary root assignable to either side. Summing the geometric progression gives the displayed bound. The denominator is at least \(5\sin(\pi/10)=5(\sqrt5-1)/4>3/2\), since \(\sin u/u\) decreases on \((0,\pi/2]\).

Nontrivial modes come in conjugate pairs, and the sum of the squared magnitudes over representatives is \(S=(1-\mu_G^2)/2\in(4/9,1/2]\). With amplitudes bounded by \(2/3\), their least possible sum fills one pair amplitude to \(2/3\) and one to \(\sqrt{S-4/9}\). This follows by concavity of the square root on the squared amplitudes with fixed sum and coordinate cap \(4/9\). Therefore
\[
 \|\widehat G\|_1\ge \mu_G+\frac43+2\sqrt{(1-9\mu_G^2)/18}>\frac53.
\]
The strict inequality follows on squaring the positive comparison \(2\sqrt{(1-9\mu_G^2)/18}>1/3-\mu_G\): the difference of squares is \((1/3-\mu_G)(3\mu_G+1/3)>0\).

## Unpadding and arbitrary masks

For a complementary-row MOD₆ top, add a single bottom literal \(b\) of weight three. It toggles the binary residue and preserves the ternary residue, so it multiplies the output sign by \((-1)^b\). Extend all old observation functions to ignore \(b\). A Boolean bottom gate reading \(D_j\) first-operand classes contributes at most \(D_j\) generators to the group of preactivation columns, by taking its top weight times each class indicator. The bias and new literal contribute at most two more generators. Therefore \(|C_0|\le 6^{D+2}\). The padded criterion proves \(D=\Omega(n^2)\) for the unpadded complementary-row circuit at a fixed positive error threshold depending on \(q,G\).

For arbitrary masks, apply [CRT slice deletion](robust-crt-mask-lower.md#moving-along-the-deletion-order) at the original unpadded input distribution. At length \(\lambda=A\log(s+2)+B\) per chunk, its steering bound gives excluded profile mass at most \(\eta+2^{L\lambda}\epsilon_{\rm orig}\), where \(L\) is fixed and \(\eta\) can be an arbitrarily small constant by choosing \(A,B\). The requisite chunks fit when \(D\le c n^2\), since \(s\le D\). If the reduced product is empty, this estimate already implies an inverse-power error floor. Otherwise the final rows are complementary on the surviving columns. Extending to a complementary-row mask changes the original classifier only on the excluded profiles. Its error is thus at most \(\eta+(1+2^{L\lambda})\epsilon_{\rm orig}\). Choose \(\eta\) below half the complementary-row margin. If \(\epsilon_{\rm orig}\le\gamma(s+2)^{-C}\) with \(C\) large and \(\gamma\) small, the complementary-row bound gives \(D>c n^2\) after reducing \(c\). The argument preserves the uniform target distribution and does not require a lower bound on the density of every individual preactivation residue.

For one bounded-weight integer linear observation per gate, after normalization truncate each observation to its central window of radius \(O(\sqrt{n\log(s+2)})\) using Hoeffding and a union bound with failure below a constant fraction of the padded margin. The truncated gate has \(O(\sqrt{n\log(s+2)})\) observation classes, counting one class for the complement of the window. The same proof yields \(s=\Omega(n^{3/2}/\sqrt{\log(n+2)})\) for exact computation in this model. One can also retain the inverse-polynomial error conclusion below a sufficiently small constant times this size.

For the common readout graph, fix the lookup bits to the desired \(G\) on the dot-product residues. The graph and its transition decoder are the [rank-one family in the previous phase bound](quadratic-modular-phase-lower.md#modular-preactivation). At the literal forced probe, every coherent cut computes the periodic target. Thus the arbitrary-mask quadratic cut bound now applies to every nonconstant lookup on the coprime period, including the singleton mask modulo five. The free padding bit is used only for the lower-bound argument.

## Constant error for arbitrary masks on the padded singleton target

For \(G=1-2[\,\cdot=0]\) on \(\mathbb Z_5\), \(L_G=11/5\), and the matching flat witness has \(\|f\|_\infty=3/\sqrt5\). For an arbitrary sign \(B\) on \(\mathbb Z_2\times\mathbb Z_3\), \(L_B\le1+2/\sqrt3\). To verify the last bound, write \(B(a,c)=U(c)+(-1)^a V(c)\), where \(U,V\) take values in \(\{0,\pm1\}\) with disjoint supports partitioning \(\mathbb Z_3\). Then \(L_B=2|\hat U(1)|+|\hat V(0)|+2|\hat V(1)|\). If \(U\) has zero, one, two, or three nonzero entries, the maximum respective values are \(5/3,2,1+2/\sqrt3,4/3\), by summing the three cube roots of unity with the indicated signs. In the case of two entries, opposite signs in \(U\) give \(2|\hat U(1)|=2/\sqrt3\), and the single \(V\) entry gives norm one. In the one-entry case the two \(V\) entries contribute at most \(4/3\). This verifies the maximum.

At uniform error \(1/200\) the phase extraction numerator after multiplying by \(\sqrt5\) is at least \(11/5-6/200-o(1)>1+2/\sqrt3\). Hence the padded singleton target already requires quadratic observation width at that error for *every* top MOD₆ mask. The statement for the unpadded singleton uses the preceding deletion step for arbitrary top masks.

Lean verifies the finite large-branch conclusion from the number of distinct digit strings and the squared numerical margin for the padded singleton. The pivot count uses the earlier [Boolean fibre bound](BooleanAffineFibers.lean). The phase, norm and rarity estimates are written proofs. [Lean digit branching](PhaseDigitBranching.lean) · [Axiom audit](phase-digit-branching-audit.log)
