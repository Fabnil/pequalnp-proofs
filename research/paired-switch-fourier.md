# Sound ternary affine covers of paired switches

Let \(m,r\) be nonnegative integers, \(a_i,b_i\in\mathbb F_3^r\) for \(i\in[m]\), and \(q\in\mathbb F_3^r\). The Boolean trace \(C\) of the affine system is the set of \((x,y)\in\{0,1\}^{2m}\) such that

\[
\sum_{i=1}^m (a_i x_i+b_i y_i)=q.
\]

Suppose every point of \(C\) avoids \((x_i,y_i)=(1,1)\) in every pair. Then

\[
|C|\le (7/3)^m.
\]

The size estimate gives \(k\ge(9/7)^m\) for a cover of all \(3^m\) legal points by \(k\) sound traces. A weighted estimate gives \(k\ge(4/3)^m\). Each trace may have a different number of equations and may contain arbitrary points outside the Boolean cube.

## Proof

Assign weight one to each of \(00,10,01\) and weight \(-2/3\) to \(11\). Soundness makes every weight on \(C\) equal to one. For \(\omega=e^{2\pi i/3}\), apply character orthogonality to the affine equations and factor the Boolean sum over pairs.

\[
|C|=3^{-r}\sum_{\lambda\in\mathbb F_3^r}
\omega^{-\langle\lambda,q\rangle}
\prod_{i=1}^m \left(1+\alpha_i+\beta_i-\tfrac23\alpha_i\beta_i\right),
\qquad
\alpha_i=\omega^{\langle\lambda,a_i\rangle},\quad
\beta_i=\omega^{\langle\lambda,b_i\rangle}.
\]

For equal \(\alpha_i,\beta_i\) the absolute value of the local factor is \(7/3\). If precisely one is one, the absolute value is \(\sqrt{31}/3\). The remaining case has absolute value \(2/3\). Take the triangle inequality and divide by the number of characters. To pass to covers, sum the size bound over the traces.

The choice \(-2/3\) minimizes the uniform local bound for these three legal weights among scalar weights on \(11\), even if the weight \(t\) may be complex. For \((\alpha,\beta)=(1,1)\) the squared modulus is \(9+|t|^2+6\operatorname{Re}(t)\). The average squared modulus for \((\omega,\omega)\) and \((\omega^2,\omega^2)\) is \(3+|t|^2-3\operatorname{Re}(t)\). If \(\operatorname{Re}(t)\ge-2/3\), the first is at least \(49/9\). If \(\operatorname{Re}(t)<-2/3\), the second is at least \(49/9\).

## Weighted cover bound and limitation

Give local states \(00,10,01,11\) weights \(2,1,1,-1\). The Fourier factor \(2+\alpha+\beta-\alpha\beta\) has modulus \(3\) whenever one phase is \(1\) or both phases are equal. Its modulus is zero when the phases are distinct nontrivial cube roots. Thus the weighted mass of any sound trace is at most \(3^m\). All its weights are positive, and the full legal set has mass \(4^m\). Any sound cover therefore has at least \((4/3)^m\) pieces.

The uniform Fourier maximum method cannot improve the cover exponent by allowing correlated weights. For arbitrary complex weights \(w(x,y)\) on the Boolean cube, let \(G\) be the sum of the monomials \(\prod_i\alpha_i^{x_i}\beta_i^{y_i}\) with coefficients \(w(x,y)\). On a single pair the linear functional

\[
\Phi(g)=\tfrac12 g(1,1)-\tfrac14\omega\,g(\omega,\omega)
-\tfrac14\omega^2\,g(\omega^2,\omega^2)
\]

has norm at most one for the maximum over all pairs of cube roots. It takes the value \(3/4\) on the monomials for \(00,10,01\) and zero for \(11\). Hence

\[
\max_{\alpha,\beta}|G(\alpha,\beta)|
\ \ge\ |\Phi^{\otimes m}(G)|
\ =\ (3/4)^m\left|\sum_{(x,y)\text{ legal}}w(x,y)\right|.
\]

For nonnegative legal weights the cover argument divides their total mass by this uniform maximum, so its best possible ratio is \((4/3)^m\). A better argument can use the restricted frequencies realized by the row space or retain cancellation between them.

## The exact volume remains open

The fibre \(x_i=0\) for every \(i\) attains \(2^m\). Exhaustive enumeration of reduced row echelon matrices gives maximum \(16\) for \(m=4,r\in\{2,3\}\). The counts of matrices are \(896260\) and \(25095280\), respectively. Rank at least \(m\) gives the upper bound \(2^m\) by projection to free coordinates. Rank below \(m/2\) gives an empty sound trace. The latter follows from Chevalley–Warning, applied to one zero bit per pair at a point with maximal Hamming weight. More than \(2r\) selected columns have a nonempty zero-sum, so flipping that zero-sum would give a point of higher weight at the same target.

At \(2r=m\), the exact bound \(2^m\) holds. Over \(\mathbb F_3\), the Boolean indicator of the affine equations has multilinear degree at most \(2r=m\) because each equality indicator is \(1-L(x,y)^2\) for an affine form \(L\). Soundness places the indicator in the tensor product of the three-dimensional spaces of local functions vanishing at \(11\). For pair \(i\) use the basis \(1-x_i,\ 1-y_i,\ (1-x_i)(1-y_i)\). In the tensor basis, the distinct top monomials rule out cancellation among highest-degree terms. Hence only degree-one local factors occur at degree at most \(m\). Holding the other pairs fixed gives \(P(00)=P(10)+P(01)\) in \(\mathbb F_3\). Since the values are zero or one, this equality holds over the integers. One can delete any occupied pair while staying in the fibre, and with all other pairs empty at most one of the two ports can be occupied. Therefore at most one port occurs anywhere in each pair, so the fibre has at most \(2^m\) points.

The proposed explanation that the affine hull of any sound trace has dimension at most \(m\) fails already for \(m=4\). Take the consecutive columns

\[
(1,0,0), (0,1,0), (0,0,1), (1,0,0),
(0,2,1), (1,2,2), (0,2,1), (2,2,2)
\]

and target \((0,2,2)\). Its seven points are 00010001, 00100010, 00101000, 01001010, 01100101, 10000001, 10010100. They are all sound. Subtract the first point from the next five, then restrict to the first five coordinates. The resulting minor has determinant \(2\) in \(\mathbb F_3\). Thus the affine hull has dimension five. This example still admits an injective projection obtained by selecting one coordinate in every pair.

## Verification

Lean checks the volume estimate, both cover bounds, the seven-point fibre and the determinant witness. This includes character orthogonality, both sets of nine local inequalities, expansion over the Boolean cube and all cardinality and weighted mass inequalities. [FourierPairedSwitch.lean](FourierPairedSwitch.lean)

Lean checks the zero-sum theorem and nonempty-rank obstruction. [PairedSwitchAffine.lean](PairedSwitchAffine.lean)

The uniform Fourier limitations and the exact bound when \(2r=m\) are proved in the text. The finite enumeration is reproducible. [Enumeration source](paired-switch-search.cpp)
