# Affine support limits for mixed-row guards

Let \(P\) be a nonnegative real polynomial of total degree at most \(d<B\) on \(m\) rows of \(B\) Boolean bits. Suppose \(P>0\) on every table containing an empty row. Restrict to the law in which the rows are independently uniform among the odd words. Parametrize each odd word by its first \(B-1\) bits and write \(Q=2^{B-1}\).

If the support of the resulting function is an affine subspace of codimension \(r\), then
\[
 r\le \frac{2d}{m}+O\!\left(1+\sqrt{d/m}\right),\qquad r\le 4d/m.
\]
If \(m>d\), the only possible affine support is the whole all-odd cube. In particular, with \(d=B-1\) and at least three rows, such an affine support has much larger density than the order \(m/2^B\) attained by independent row guards for fixed \(m\). This bounds correlated guard supports arising from one arbitrary linear checksum, allowing different linear maps in each row and arbitrarily large nonnegative weights.

## Every checksum row map must be surjective

Fix all the other rows to arbitrary odd values and vary one full row. Since its score has degree below \(B\), the sum of its values on even inputs equals the sum on odd inputs, by cancellation of each monomial at a missing coordinate. The even sum is positive by nonnegativity and the value at the empty row. Hence the support on the all-odd cube meets every row line.

Represent an affine support as the fiber at \(z\) of a surjective map \(L:(\mathbb F_2^{B-1})^m\to\mathbb F_2^r\), and write \(L_i\) for each row block. Taking other row coordinates zero shows \(z\in\operatorname{im} L_i\). Varying just another row \(j\) shows \(\operatorname{im}L_j\subseteq\operatorname{im}L_i\), because every such line must meet the fiber. Consequently each \(L_i\) is itself surjective.

## Character costs forbid concentrated affine support

For \(a\in\mathbb F_2^{B-1}\), the character indexed by \(a\) on an odd row has two possible raw Walsh representatives, with supports given by \(a\) and its complement in the full \(B\) coordinates. Their minimum degree is \(w(a)=\min(|a|,B-|a|)\). The restriction of a raw degree-\(d\) polynomial thus has zero Fourier coefficient at any character \((a_i)_i\) with \(\sum_i w(a_i)>d\).

For each \(\alpha\in\mathbb F_2^r\), the character at \((L_i^{\mathsf T}\alpha)_i\) takes one sign throughout the affine support. Its Fourier coefficient has nonzero magnitude because \(P\) is nonnegative with positive mass there. Therefore every \(\alpha\) satisfies
\[
  \sum_i w(L_i^{\mathsf T}\alpha)\le d.
\]
In a fixed row choose \(r\) independent coordinates of the injective map \(L_i^{\mathsf T}\). For uniform \(\alpha\), their Hamming weight \(X\) is \(\operatorname{Bin}(r,1/2)\); the full weight and its complement are at least \(X\) and \(r-X\), respectively. Thus
\[
 \mathbb E_\alpha w(L_i^{\mathsf T}\alpha)\ge\mathbb E\min(X,r-X)\ge (r-\sqrt r)/2.
\]
The same expectation is at least \(r/4\): use the displayed bound for \(r\ge4\), check \(r=2,3\) directly, and for \(r=1\) use that the nonzero image has cost at least one. Averaging and summing over rows gives both bounds. Every nonzero \(\alpha\) costs at least one in each row, so \(m>d\) forces \(r=0\).

## Several cosets of one quotient

More generally, suppose the support is contained in \(s\) fibers of a common quotient \(L\) whose row blocks are all surjective. For \(0\le d/(mr)\le1/2\) and \(r>0\), it meets at least
\[
 2^{r-1-rH_2(d/(mr))}
\]
fibers, where \(H_2\) is binary entropy. In particular, if it is a union of complete fibers, its density on the all-odd cube is at least \(2^{-1-rH_2(d/(mr))}\). For a general union the surjectivity of the individual row maps is a hypothesis here.

Indeed, push the score's mass to \(\mathbb F_2^r\). The Fourier coefficient indexed by \(\alpha\) is zero unless \(\sum_i w(L_i^{\mathsf T}\alpha)\le d\). Denote this set of admissible characters by \(F\). For \(\lambda\ge0\), Hölder's inequality and the independent-coordinate projection in each row give
\[
 \begin{aligned}
 |F|&\le e^{\lambda d}\sum_\alpha e^{-\lambda\sum_i w(L_i^{\mathsf T}\alpha)}\\
 &\le 2^r e^{\lambda d}\prod_i
       \Bigl(\mathbb E_\alpha e^{-\lambda m w(L_i^{\mathsf T}\alpha)}\Bigr)^{1/m}\\
 &\le 2 e^{\lambda d}(1+e^{-\lambda m})^r.
 \end{aligned}
\]
The last inequality uses \(e^{-t\min(X,r-X)}\le e^{-tX}+e^{-t(r-X)}\). Optimize \(\lambda\) to get \(|F|\le 2^{1+rH_2(d/(mr))}\), taking a limit at zero. The pushforward is nonnegative, so every Fourier coefficient has magnitude at most its mean. Fourier inversion bounds the value at any point by \(|F|\) times that mean, forcing at least \(2^r/|F|\) positive points. This proves the claim without any assumption on the score's magnitudes within the fibers.

## Quotients whose row maps are not all surjective

Suppose \(m>d\), the common quotient is still surjective, and exactly \(s\) fibers carry positive mass. There is a bound without a surjectivity hypothesis on each row map:
\[
 s^2\ge (1-d/m)2^r.
\]
Put \(U_i=\operatorname{im} L_i\). By varying all other rows, all cosets of \(U_i\) in the quotient occur as row lines, since the images of all row maps together span the quotient. The line-hitting property implies the \(s\) occupied fibers meet each such coset, so \(2^{r-\dim U_i}\le s\). Each admissible character of the pushforward vanishes on \(U_i\) for at least \(m-d\) rows, because every nonzero row character costs at least one raw degree. Count these pairs of characters and rows to get \(|F|(m-d)\le ms\). Nonnegativity and Fourier inversion as above give \(s|F|\ge 2^r\). This proves the bound.

## Arbitrary weights and nonlinear checksums

For a nonzero restriction of any real degree-\(d\) score to the all-odd product, let \(\nu\) be its squared-score law under the uniform product law. For row \(i\) and outside values \(y\), let \(p_i(y)\) be the uniform fraction of odd row values where the restricted score is nonzero. Then
\[
 \sum_i \mathbb E_{y\sim\nu_{-i}}\log\frac1{p_i(y)}\le4d,
\]
with natural logarithms. Thus if every nonempty row fiber has fraction at most \(p\), then \(d\ge (m/4)\log(1/p)\). There exists a support point at which all but at most \(\lfloor4d/\ln 2\rfloor\) row fibers have support fraction at least one half. Indeed some point under \(\nu\) has sum of row log inverse fractions at most \(4d\), and each fiber of fraction less than one half contributes more than \(\ln 2\). For a nonnegative guard this is a positive point.

Fix the outside values and choose any coordinate of the row as the omitted parity pivot. The remaining coordinates give an ordinary uniform Boolean cube. Let \(f\) be the score on this cube. Its entropy obeys \(\operatorname{Ent}(f^2)\ge \mathbb E[f^2]\log(1/p_i(y))\), since the squared-score law is supported on a fraction \(p_i(y)\) of the cube. The cube logarithmic Sobolev inequality gives \(\operatorname{Ent}(f^2)\le2\sum_S|S|\widehat f(S)^2\). In the convention of [Falik and Samorodnitsky, equation (4)](https://arxiv.org/pdf/math/0512636#page=4), the Dirichlet form is \(\mathbb E_x\sum_j(f(x)-f(x^{\oplus j}))^2=4\sum_S|S|\widehat f(S)^2\) by Parseval, and their inequality bounds it below by \(2\operatorname{Ent}(f^2)\).

Changing the parity pivot permutes the Fourier characters up to unit signs. A character whose two raw representatives have weights \(w,B-w\) acquires weight \(w\) for \(B-w\) pivots and weight \(B-w\) for \(w\) pivots. Its average weight is \(2w(B-w)/B\le2\min(w,B-w)\). Thus the slice entropy is at most four times its Fourier energy weighted by minimum raw degree.

Average this row inequality over the uniform outside values and sum over rows. Parseval identifies the sum of the minimum-degree energies with the global weighted Fourier energy. This is at most \(d\,\mathbb E[P^2]\) because no nonzero global coefficient exceeds the raw total degree budget. Dividing by \(\mathbb E[P^2]\) gives the claimed inequality. Empty slices have zero weight under the squared-score law.

In particular, suppose the support lies in \(s\) checksum classes of \(\sum_i H_i(x_i)\), for arbitrary nonlinear row maps \(H_i\) into \(\mathbb F_2^r\) with exactly uniform output on uniformly odd rows. Every row fiber has fraction at most \(s2^{-r}\). Therefore \(r-\log_2 s\le4d/(m\ln 2)\) for arbitrary weights within or across those classes. For surjective linear row maps and \(m>d\), the earlier Fourier argument gives the sharper conclusion that every quotient class contains support, since the pushforward has no nonconstant admissible character. All claims here use written proofs.
