# Exact Boolean moment profiles by Fourier inversion

Let \(X=\{0,1\}^n\), \(0\le d\le n\) and \(D=\sum_{j=0}^d\binom nj\). For \(S\subseteq[n]\) put \(m_S(x)=\prod_{i\in S}x_i\). The integer degree-\(d\) moment profile of a Boolean labeling \(z:X\to\{0,1\}\) is
\[
M(z)=\left(\sum_{x\in X}z(x)m_S(x)\right)_{|S|\le d}\in\mathbb Z^D.
\]

**Theorem.** Fix any integer \(q\ge2\). Give the values \(z(x)\) independent fair Bernoulli laws. For every \(g\in(\mathbb Z/q)^D\),
\[
\left|q^D\Pr[M(z)\bmod q=g]-1\right|
\le (q^D-1)\exp\left(-\frac{2^{n-d+1}}{q^2}\right)=:\varepsilon.
\]
In particular, if \(\varepsilon<1\), every modular profile occurs and at least \(q^D\) distinct exact integer profiles occur. The distribution on modular profiles also has min-entropy at least \(D\log_2 q-\log_2(1+\varepsilon)\).

**Proof.** For \(\theta\in(\mathbb Z/q)^D\), let \(P_\theta(x)=\sum_S\theta_Sm_S(x)\pmod q\). When \(\theta\ne0\), choose an index \(S\) maximal under inclusion with \(\theta_S\ne0\). Fix every coordinate outside \(S\) arbitrarily. The alternating sum of \(P_\theta\) on the resulting coordinate subcube equals \(\theta_S\). Indeed, for a monomial \(T\) omitting a coordinate in \(S\), pairing points along that coordinate cancels its signed values. The monomial for \(T=S\) contributes only at the point whose coordinates in \(S\) are all \(1\), with sign \(+1\). The remaining monomials have \(T\supsetneq S\) and zero coefficient. Thus each fibre contributes a point with \(P_\theta(x)\ne0\), and its support has size at least \(2^{n-|S|}\ge2^{n-d}\). This argument works for composite \(q\), since the alternating sum only uses addition and subtraction.

Let \(\nu\) be the law of \(M(z)\bmod q\). Independence implies
\[
\widehat\nu(\theta)
=\mathbb E e^{2\pi i\ \theta\cdot M(z)/q}
=\prod_{x\in X}\frac{1+e^{2\pi i P_\theta(x)/q}}2.
\]
For any nonzero residue \(a\), the absolute value of its factor is at most \(\cos(\pi/q)\). Since
\(1-\cos(\pi/q)=2\sin^2(\pi/(2q))\ge 2/q^2\), it is at most \(e^{-2/q^2}\). All other factors are at most \(1\). The support bound gives \(|\widehat\nu(\theta)|\le\exp(-2^{n-d+1}/q^2)\) for each nontrivial character. Fourier inversion gives the asserted bound after summing over those \(q^D-1\) characters. The min-entropy bound follows from \(\max_g\nu(g)\le (1+\varepsilon)q^{-D}\).

**Punctured cubes.** For any \(A\subseteq X\), define the profile by summing only over \(A\). The same Fourier proof replaces \(2^{n-d}\) by the minimum number of nonzero evaluations *on \(A\)* over nontrivial characters. In particular one can use \(2^{n-d}-|X\setminus A|\) when this is positive. Deleting all points of one degree-\(d\) monomial's support removes exactly \(2^{n-d}\) points and forces its moment to zero.

**Unrestricted gate lower bound.** Fix \(0<\alpha<\tfrac12\) with \(\alpha+h_2(\alpha)<1\), where \(h_2\) denotes binary entropy, and set \(d=\lfloor\alpha n\rfloor\). For every sufficiently large \(n\), some reachable exact profile requires \(\Omega_\alpha(D)\) gates for *every* representative. The circuits have \(n\) input bits, two constants, a single output bit and any Boolean function of two inputs at each gate. Gates have unrestricted depth and negation. There is one circuit per labeling, with no uniformity assumption.

To prove this, choose \(c>0\) such that \(\alpha+h_2(\alpha)+2c<1\), and take \(q=2^{\lfloor cn\rfloor}\). The binomial bound \(D\le 2^{h_2(\alpha)n}\) gives
\[
D\log q < 2^{n-d+1}/q^2
\]
for sufficiently large \(n\), since the left side is at most \(cn\log 2\cdot 2^{h_2(\alpha)n}\) and the right side is at least \(2\cdot 2^{(1-\alpha-2c)n}\). Thus the logarithm to base \(2\) of the number of integer profiles is at least \(D\lfloor cn\rfloor\). Each size-at-most-\(s\) circuit can be described by the number of gates, a topologically ordered list of gate types and ordered pairs of earlier wires, and an output wire. Their number is at most
\[
(s+1)(n+s+2)\bigl(16(n+s+2)^2\bigr)^s.
\]
For \(s\le D\le2^n\) and \(n\ge2\), this has logarithm at most \(2n+3+(2n+6)s\). In particular \(s=\lfloor cD/8\rfloor\) yields fewer circuits than reachable profiles for large enough \(n\). Each circuit realizes only one profile.

For \(\alpha=1/8\), for example, \(h_2(1/8)+1/8<0.67\), and one can use \(c=1/8\). In this regime the older counting benchmark \(\Omega(D_{\le d-1}/n)\) has order \(D/n\), since \(D_{\le d-1}=\Theta_\alpha(D)\), and the bound here rules out size \(O(D^{1-\delta}\operatorname{poly}(n))\) for any fixed \(\delta>0\) as a worst-case exact synthesis guarantee. The result concerns an existential profile for each sufficiently large \(n\). It neither gives an efficiently named sequence of profiles nor rules out synthesis from a restricted succinct input format. For larger degrees the stated regime need not hold.

**Scope of the proof.** The minimum-support estimate is an instance of the finite-grid polynomial theorem of Bishnoi, Clark, Potukuchi and Schmitt. For the Boolean cube their distinct coordinate values differ by a unit in every \(\mathbb Z/q\), and the short alternating-sum proof above also explains the composite-modulus case. The Fourier profile estimate uses the minimum-support bound for *every* nontrivial modular character. The adjacent Lean file proves the minimum-support bound directly for arbitrary integer moduli. It also proves that evaluations on any radius-d Hamming ball determine all modular coefficients of degree at most d. The product estimate, Fourier inversion and circuit count are proved in this note.

[Bishnoi, Clark, Potukuchi and Schmitt, On zeros of a polynomial in a finite grid](https://arxiv.org/abs/1508.06020).
