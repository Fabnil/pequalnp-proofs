# Common limits in different affine coordinate systems

For \(q(x,y)=x\cdot y\bmod 2\) on \(2n\) input bits, a disjunction of conjunctions of at most two affine-basis CNFs needs \(\exp(\Omega(\sqrt n))\) gates to compute either label exactly. In each factor a CNF reads its own invertible affine image of the input. Different factors and different branches may use unrelated images. The bound counts gates, with sharing allowed, and an \(\exp(O(\sqrt n))\) upper bound already uses one basis. This proves the common-limit step in Riazanov, Sofronova and Sokolov's Problem 20 for inner product, using a Fourier estimate to produce the common limits. [Problem 20 and Definition 1](https://doi.org/10.4230/LIPIcs.ITCS.2026.112)

## Two simultaneous limits

Write \(V=\mathbb F_2^{2n}\) with uniform measure \(\mu\). Let \(X\subseteq\{q=b\}\) have density \(\alpha>0\). For an affine map \(L:V\to\mathbb F_2^M\), say that \(z\in V\) is a \(k\)-limit of \(X\) in \(L\) if every set of at most \(k\) output coordinates of \(L(z)\) agrees with \(L(x)\) for some \(x\in X\). The agreeing point can depend on the coordinate set. The complete width-\(k\) CNF \(F_L\) on the \(M\) output bits forbids every pattern on at most \(k\) bits not realized by \(L(X)\). Its pullback is exactly the indicator of these limits.

Fix \(C\), and let \(L_1,L_2\) have at most \(Cn\) output coordinates each. Write \(r_i=M_i-\operatorname{rank}L_i\) for the codimension of the affine image and \(r=\max_i r_i\). The rank is that of the linear part. There is a \(c_C>0\) such that if \(k\ge1\) and
\[
 r+\log_2(8/\alpha)\le c_C n/k,
\]
then the common \(k\)-limits of \(X\) in \(L_1,L_2\) outside the label \(b\) have ambient measure at least \(\alpha/4\). The analogous assertion holds for a target whose sign has maximum Walsh coefficient at most \(2^{-\beta n}\) for fixed \(\beta>0\), with the constant depending on \(\beta\).

## Fourier estimate

A width-\(k\) CNF \(F\) in independent coordinates has squared Fourier tail at weights greater than \(d\) at most \(A 2^{-a d/k}\) for absolute constants \(A,a>0\), regardless of the number of clauses. To see this, leave each coordinate free with probability \(p=1/(C_0 k)\) for a sufficiently large constant \(C_0\), and otherwise fix it to a uniform bit. The switching lemma makes the probability that the restricted decision-tree depth exceeds \(t\) at most \(2^{-\Omega(t)}\). A decision tree of depth at most \(t\) has degree at most \(t\), so the expected squared Fourier tail of the restriction above \(t\) is at most this probability. For each set \(S\) of original coordinates the contribution of \(\hat F(S)^2\) to that expectation is \(\Pr[\operatorname{Bin}(|S|,p)>t]\). Indeed, fixing the free coordinate set and averaging over the fixed bits cancels all cross terms in the restricted Fourier coefficients. Take \(t=\lfloor p d/2\rfloor\). For \(|S|>d\), the binomial probability is bounded below by an absolute positive constant when \(pd\) exceeds a constant. Enlarging \(A\) handles smaller \(pd\). [Håstad switching lemma in the decision-tree form, Theorem 4](https://eccc.weizmann.ac.il/report/2020/186/)

Let \(Q_i\) be the projection of \(F_{L_i}\) to Fourier weights at most \(d=\lfloor\gamma_C n\rfloor\). Choose \(\gamma_C>0\) small enough that each projected support size is at most \(2^{n/4}\), by the binomial entropy bound. Parseval and Cauchy–Schwarz bound the Fourier coefficient sum in absolute values by \(2^{n/8}\) per factor, since \(\|F_{L_i}\|_2\le1\). Set \(f_i=F_{L_i}\circ L_i\), \(p_i=Q_i\circ L_i\). Pulling back sends each character to a signed character. Collisions among the resulting characters cannot increase the sum of absolute coefficients.

The image of a uniform input under \(L_i\) is uniform on its affine image, by equality of fiber sizes. Its density relative to the full output cube is \(2^{r_i}\) on that image, so restricting a squared error to the image increases its expectation by at most \(2^{r_i}\). Thus
\[
\|f_i-p_i\|_2\le\epsilon_i,\qquad
\epsilon_i\le A'2^{r_i/2-a_C n/k},\qquad \|p_i\|_2\le1+\epsilon_i.
\]
There is no joint independence assumption on \(L_1,L_2\). Cauchy–Schwarz in the original uniform input gives
\[
\|f_1 f_2-p_1p_2\|_1
\le \|f_1-p_1\|_2\|f_2\|_2 + \|p_1\|_2\|f_2-p_2\|_2
\le \epsilon_1+(1+\epsilon_1)\epsilon_2.
\]
The product \(p_1p_2\) has Fourier coefficient sum in absolute values at most the product of those of the two factors, by character multiplication. Every Walsh coefficient of \(h=(-1)^q\) has magnitude \(2^{-n}\), since \(\hat h(a,c)=2^{-n}(-1)^{a\cdot c}\) by summing over \(y\). Therefore
\[
|\mathbb E[h f_1f_2]|\le \epsilon_1+(1+\epsilon_1)\epsilon_2+2^{-3n/4}.
\]
Under the stated hypothesis the right side is at most \(\alpha/2\), by choosing \(c_C\) small enough. The intersection contains \(X\), so \(\mathbb E[f_1f_2]\ge\alpha\). Its measure on the opposite label is \((\mathbb E[f_1f_2]-(-1)^b\mathbb E[h f_1f_2])/2\ge\alpha/4\). This gives a common limit against the two maps simultaneously.

## Lower bound with gate sharing

Suppose an exact circuit for \([q=b]\) is an OR of \(t\) branches. Each branch is a conjunction of at most two CNFs with separate affine probe maps. Assume at most \(Cn\) ports per map and deficiency at most \(r\). Use \(S\) for the total number of gates, with the unbounded-fan-in affine probes at the input, and allow arbitrary sharing. Count only present branches and distinct clauses, deleting repetitions. A branch \(X\) has density \(\alpha\ge1/(4t)\). Each of its constituent CNFs accepts all of \(X\). Any common \(k\)-limit outside \(q=b\) must be rejected by at least one clause of that branch.

A clause's failure is an affine cell. If its rank is at most \(k\), a subset of at most \(k\) of its own probes determines that cell. Being a limit in the clause's map prevents it from falling in the failure cell, since \(X\) does not meet the cell. Higher-rank failure cells have ambient density at most \(2^{-k}\). Thus all distinct clauses of the branch can cover at most \(S\,2^{-k}\) of the common limits outside the label. Lean checks the spanning-subset argument and the avoidance of such cells even with dependent probes. [Rank and limits](AffineLimitRank.lean)

Choose \(k=\lceil\log_2(32St)\rceil\). This makes \(S\,2^{-k}\le 1/(32t)<\alpha/4\), a contradiction whenever \(r+\log_2(8/\alpha)\le c_C n/k\). In particular exact computation requires
\[
(\log_2(2S))\big(r+\log_2(2S)\big)=\Omega_C(n).
\]
This uses \(t\le S\), as each top term is a gate. For invertible bases \(r=0\), giving \(S\ge\exp(\Omega(\sqrt n))\). For \(r=o(n/\log n)\) it also rules out polynomial size in the dependent-port model.

The \(\exp(\Omega(\sqrt n))\) conclusion with negated inputs also follows directly from the Fourier argument. For a factor CNF of size at most \(S\) on independent coordinates use Tal's tail bound for depth two, \(A2^{-a d/\log(2S)}\). Its complement has the same nonconstant coefficients up to sign. Apply the two-factor correlation bound with \(d=\lfloor\gamma n\rfloor\) and \(k\) replaced by \(\log(2S)\). One-sidedness of a branch converts this correlation bound to its accepting mass. This also gives the stated redundancy tradeoff without distributing any circuits. [Tal, Theorem 1](https://doi.org/10.4230/LIPIcs.CCC.2017.15)

## Matching construction and common-limit obstruction

Partition the \(n\) coordinate pairs into \(B=\lceil n/\ell\rceil\) blocks of size at most \(\ell\). For each block and each label, a CNF in the raw coordinates can forbid every wrong assignment to that block. It uses width at most \(2\ell\) and at most \(2^{2\ell}\) clauses. A branch sets the inner-product bit of each block to a prescribed value and is one CNF in the identity basis. Use an OR of the \(2^{B-1}\) branch patterns with the required total parity. All bottom clauses can be shared so that the gate count is \(O(B\,2^{2\ell}+2^B+n)\). Taking \(\ell=\lceil\sqrt n\rceil\) gives \(\exp(O(\sqrt n))\).

For any \(k\ge2\), take \(\ell=\lfloor k/2\rfloor\) and use just the branch with all block labels zero. It lies in \(q=0\), has density at least \(2^{-\lceil n/\ell\rceil}\), and its identity-basis \(k\)-limits are precisely the branch itself. Such a point must satisfy its defining width-\(k\) CNF. This shows that the \(n/k\) scale in the exponent of the common-limit theorem is tight up to constants, already for one map.

## Applications to the two representations

For the pinned width-three inner-product verifier, the most significant witness bit is \(q\), a fixed address of the ordered cut supplies this bit, and one fixed sparse cover flag also supplies it. The sparse cover bound applies when the circuit input consists of the \(2n\) actual pins, with the stated condition on the two maps per branch. For the cut, specialize the fixed state and within-block address first. Drop constant probe ports. The bound applies if each resulting map on the pins meets the deficiency hypothesis. For example, maps that keep affine probes on the pins separate from affine probes on the address preserve independence of the pin basis. An invertible map on the combined pins and address can induce dependent probes after specialization, so the original cut map's invertibility alone is insufficient. Gate sharing and the number of gates on the specialized output are both respected. [Verifier and two projections](coset-depth-three.md)

The same common-limit proof gives a relative version for two affine cosets on an affine promise \(V\), with densities measured uniformly on \(V\). Let \(\lambda\) be the minimum number of probe ports from the union of the two maps whose linear parts sum to the separating character on the direction space of \(V\). Take \(d=\lfloor(\lambda-1)/2\rfloor\). Every term of the pulled-back product \(p_1p_2\) then has zero correlation with the target, since it uses at most \(2d<\lambda\) probes. The support-size and ambient-flatness estimates are unnecessary in this case. This gives the conclusion for \(r+\log_2(8/\alpha)\le c\lambda/k\), with \(r\) calculated on \(V\), even when the total number of ports is large. If the character is outside their span, every joint port assignment is balanced between the two cosets.

## More than two maps

For \(g\) maps with at most \(M\) ports and deficiency at most \(r\) each, put \(H=1+\log_2(2+k\log_2(M+2))\) and \(u=\lceil g/2\rceil\). The same \(\alpha/4\) conclusion holds when
\[
 (r+\log_2(16g/\alpha))(A k H)^u \le c n
\]
for suitable absolute constants \(A,c>0\). This uses different truncation degrees for successive pairs. The equal-degree two-factor proof alone gives no uniform control of a product of three approximations on a common rare event.

Each complete limit CNF has at most \((2M+2)^{k+1}\) clauses. Tal's levelwise Fourier coefficient sum bound gives \(\log_2\|\widehat p\|_1\le B H(d+1)\) for the degree-\(d\) projection after affine pullback. The same bound holds for its logarithmic supremum norm. Pair the factors in any fixed order. In pair \(j\) choose common degree
\[
 d_j=\left\lceil B' k\left(r+\log_2(16g/\alpha)
                  +H\sum_{i<j}(d_i+1)\right)\right\rceil
\]
with \(B'\) sufficiently large. Telescope the product, taking supremum norms for preceding complete pairs and using Cauchy–Schwarz for the single preceding projection in the current pair, if it exists. Its \(L^2\) norm is at most two. Each replacement has \(L^1\) error at most \(\alpha/(8g)\) by the width tail bound and the chosen degree. The recurrence gives \(H\sum_{j\le u}(d_j+1)\le(r+\log_2(16g/\alpha))(A k H)^u\) for an absolute \(A\). The product coefficient sum is at most \(2^{n/2}\) with \(c\) sufficiently small, so its signed correlation with inner product is at most \(2^{-n/2}\). This gives the correlation and opposite-label mass as before. [Tal, Theorem 37(3)](https://doi.org/10.4230/LIPIcs.CCC.2017.15)

For polynomial-size exact circuits with separate bases, the same low-rank clause argument works for up to \((2-\varepsilon)\log_2 n/\log_2\log_2 n\) maps in each term, for any fixed \(0<\varepsilon<2\) and sufficiently large \(n\). Here \(k=O(\log n)\), \(H=O(\log\log n)\), and \(r=0\). This is a per-branch condition. Partitioning a large collection of probes into independent lists can split the probes of a single clause, so it does not give such a decomposition of a general affine-literal CNF.

For small clause rank there is a separate bound with arbitrary probes. A conjunction of affine clauses with failure ranks at most \(k\) that accepts only one label of inner product has density at most \((1-2^{-k})^n\). On a current slice, choose an active failure cell and express it as \(T(z)=0\) for a surjective affine map \(T\) of rank \(v\le k\). Every accepted point satisfies \(T(z)\ne0\). The hyperplanes \(a\cdot T(z)=1\) over nonzero \(a\) exclude the failure cell, have half the ambient measure, and on average retain the fraction \(2^{v-1}/(2^v-1)\) of accepted points. One therefore increases the conditional acceptance density by a factor of at least \(1/(1-2^{-k})\). Repeating gives an accepted affine flat. Its direction is isotropic for the nondegenerate polar form of inner product, so it has codimension at least \(n\). Comparing its density one with the accumulated increases proves the bound. For \(k=2\) this is attained by the \(n\) clauses \(\neg x_i\vee\neg y_i\).

A higher-moment argument using complex noise gives stronger bounds for more than two maps. It replaces the paired hierarchy by \(L^p\) approximation and Hölder's inequality on the original cube. [Higher-moment proof](affine-limits-higher-moments.md)
