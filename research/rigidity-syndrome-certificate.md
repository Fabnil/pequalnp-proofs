# Certifying binary rigidity with block syndromes

For a binary matrix \(A\) of order \(n\), let \(R_r(A)\) be the minimum Hamming distance from \(A\) to a matrix of rank at most \(r\) over \(\mathbb F_2\). The Desk threshold for integers \(r,t\ge 1\) with \(r+1\le n\) and \(2r4^t\le n\) is
\[
D_{r,t}(n)=\min\left\{\left\lfloor\frac{n(n-r)}4\right\rfloor,\left\lfloor\frac{nt(n-r)}{2(r+1)}\right\rfloor\right\}.
\]
The test certifies \(R_r(A)>D_{r,t}(n)\) on a specified logarithmic rank range. This is the larger rounding used in the parent largeness proof. The synthesis card uses \(D^-_{r,t}(n)=\lfloor n\min(\lfloor(n-r)/2\rfloor,\lfloor t(n-r)/(r+1)\rfloor)/2\rfloor\). Since \(D^-_{r,t}(n)\le D_{r,t}(n)\), soundness also holds there. The input consists of the \(n^2\) explicit entries and parameters \(r,t\). [Parent largeness proof](https://opengoat.com/c/pnp/t/874e0bb97269f4757cb91bfaa9b1fcc16ea70d9996743c5c08bf97161fd9722c.json) · [Synthesis card](https://opengoat.com/c/pnp/t/7066a03b6c246fb40c8045e4e3d89095c7441bd82bbeb7bec9dbef3e38767524.json)

## Deterministic test

Fix an integer \(C\ge 1\). Put
\[
b=\lfloor\log_2 n\rfloor,\qquad u=\lfloor b/2\rfloor,\qquad h=r+u,\qquad
g=\lfloor n/h\rfloor,\qquad L=\left\lceil\frac{th}{r+1}\right\rceil.
\]
Assume \(n\ge 2^{24}\), \(b\le r\le Cb\), \(h\le n/10\), and
\[
V=\sum_{i=0}^{L-1}\binom hi\le 2^{u-2}.
\tag{1}
\]
Use zero for \(\binom hi\) when \(i>h\). The test rejects inadmissible parameters and parameters failing these bounds. In each of the first \(g\) disjoint, consecutive \(h\)-row blocks, write \(a_j\in\mathbb F_2^h\) for column \(j\) of the block. Accept if every nonzero \(z\in\mathbb F_2^h\) in every block satisfies
\[
\left|\sum_{j=1}^n(-1)^{z\cdot a_j}\right|^3\le n^2.
\tag{2}
\]
This uses exact integer arithmetic. Enumeration costs \(O(gn h 2^h\operatorname{polylog}n)\) bit operations, polynomial in the input length for fixed \(C\). The parameter checks can be done first using integers. For example, before computing \(4^t\), reject \(t>b\), which violates admissibility.

**Soundness.** Fix any target matrix \(Y\) of rank at most \(r\) and any checked row block. The projected columns of \(Y\) lie in a linear subspace \(U\subseteq\mathbb F_2^h\) of dimension at most \(r\). Extend \(U\) to dimension \(r\) and choose a surjection \(H:\mathbb F_2^h\to\mathbb F_2^u\) that vanishes on it. For a uniformly chosen column index \(j\), the law \(\nu\) of \(H a_j\) has normalized character expectations at most \(n^{-1/3}\) in absolute value for nonzero characters, by (2) and injectivity of \(H^\mathsf T\). With \(\pi\) uniform on \(\mathbb F_2^u\), character orthogonality and Cauchy–Schwarz yield
\[
\|\nu-\pi\|_{\rm TV}
\le \tfrac12\sqrt{2^u\sum_s(\nu(s)-2^{-u})^2}
=\tfrac12\sqrt{\sum_{z\ne0}\left|\mathbb E_{s\sim\nu}(-1)^{z\cdot s}\right|^2}
\le \tfrac12 n^{-1/12}\le\tfrac18.
\]
The first inequality uses the convention \(\|\nu-\pi\|_{\rm TV}=\tfrac12\sum_s|\nu(s)-\pi(s)|\). In the last bound use \(2^{u/2}\le n^{1/4}\).

A column with fewer than \(L\) changes has syndrome in \(H(\{x:\operatorname{wt}(x)<L\})\). This event has uniform probability at most \(V/2^u\le1/4\). It therefore has \(\nu\)-probability at most \(3/8\). At least \(5n/8\) columns of each checked block require at least \(L\) changes. Adding the disjoint contributions gives
\[
d_H(A,Y)\ge\frac{5n}8gL\ge\frac{9n^2t}{16(r+1)}
>\frac{nt(n-r)}{2(r+1)}\ge D_{r,t}(n).
\]
Here \(gh\ge n-h\ge9n/10\). The strict comparison holds before taking floors, including for the first-branch minimum.

**Random acceptance.** For uniform \(A\), a fixed sum in (2) consists of \(n\) independent fair signs. The exponential moment bound \(\mathbb E e^{\lambda X}=\cosh\lambda\le e^{\lambda^2/2}\) for such a sign gives failure probability at most \(2e^{-n^{1/3}/2}\). There are at most \(g(2^h-1)\le n^{C+3/2}\) sums. For all parameters obeying the bounds, the acceptance probability is at least \(1-2n^{C+3/2}e^{-n^{1/3}/2}=1-o(1)\).

**A simple parameter range.** For fixed \(C\), condition (1) holds whenever
\[
1\le t\le \eta_C b,\qquad \eta_C=\frac{1}{16(C+1)^2}.
\]
Indeed, \((L-1)/h<t/(r+1)\le\eta_C\). The volume estimate gives \(V\le 2^{hH_2(\eta_C)}\), where \(H_2(x)=-x\log_2 x-(1-x)\log_2(1-x)\). This follows by applying the binomial expansion to \((x+(1-x))^h\) and lower-bounding the common probability of strings of weight at most \(xh\) by \(2^{-hH_2(x)}\) for \(x\le1/2\). Put \(a=C+1\ge2\). Using \(-(1-x)\log_2(1-x)\le 2x\) and \(\log_2 a\le a-1\) gives
\[
aH_2(\eta_C)\le\frac{6+2\log_2 a}{16a}\le\frac{4+2a}{16a}\le\tfrac14.
\]
As \(h\le(C+1)b\) and \(b\ge24\), we have \(V\le2^{b/4}\le2^{u-2}\). For example, for all sufficiently large \(n\), the family \(r=b\) and \(t=\lfloor b/64\rfloor\) is admissible and the exact lower bound holds on a \(1-o(1)\) fraction of its inputs. The direct volume check (1) also allows parameters outside this simple sufficient range.

## Comparison with known strong rigid sets

Alon and Cohen prove that sufficiently small bias implies strong rigidity and give a block reduction in §§4.1 and 6. Their result and a deterministic parity check already imply a qualitative certificate for logarithmic rank and \(t\) at most a sufficiently small constant multiple of \(\log n\). In §4.1 they note the exponential loss from comparing the entire block distribution to uniform and use convolution to reduce the bias. The calculation above compares only the quotient by the prospective solution subspace to uniform. The resulting factor is \(2^{(h-r)/2}\), with the correction radius controlled by (1). This gives an explicit one-step test with a direct strict comparison to the Desk threshold. [Alon and Cohen, Theorem 3 and §§4.1, 6](https://www.tau.ac.il/~nogaa/PDFS/rigid5.pdf)

For an explicit accepted family on a subsequence of orders, take \(q=2^{2^s}\), \(n=q^2\), and index columns by \((x,y)\in\mathbb F_q^2\). In each row block let row \(i\), indexed from zero, have entry \(\operatorname{Tr}_{\mathbb F_q/\mathbb F_2}(xy^i)\). The leftover rows can continue this cyclic pattern. For a nonzero parity \(z\) the resulting sum averages to zero over \(x\) unless \(\sum_i z_i y^i=0\). This polynomial has at most \(h-1\) roots, so the bias is at most \((h-1)/q\le n^{-1/3}\) for sufficiently large \(n\). Entries are computable in \(\operatorname{polylog} n\) time on this subsequence using a quadratic tower. Start at \(\mathbb F_2\) with the trace-one element \(a=1\). At each step adjoin a root \(w\) of \(w^2+w+a\), which is irreducible since the image of \(z\mapsto z^2+z\) is the trace-zero hyperplane. The new trace-one element is \(aw\), since the relative trace of \(w\) is one. The tower has \(s\) levels, with a constant number of lower-level operations per arithmetic operation. [Alon, Goldreich, Håstad and Peralta, finite-field small-bias construction](https://www.math.tau.ac.il/~nogaa/PDFS/aghp4.pdf)

## Limitation of fractional packing of rank excesses

For a Cartesian rectangle \(Q=I\times J\), let its certified local cost be \(c_Q=(\operatorname{rank}(A[I,J])-r)_+\). Any rank-at-most-\(r\) target incurs at least \(c_Q\) changes in that rectangle, since the rank of a change matrix is at most its number of nonzero entries. Given any nonnegative weights \(w_Q\) with \(\sum_{Q\ni (i,j)}w_Q\le1\) for each cell, \(\sum_Q w_Q c_Q\) is a valid rigidity lower bound. Every such bound satisfies
\[
\sum_Qw_Q c_Q\le\frac{n^2}{4r}.
\tag{3}
\]
To see this, write \(s=\operatorname{rank}(A[I,J])\le\min(|I|,|J|)\). If \(s>r\), then \(4r(s-r)\le s^2\le |I||J|\), since \((s-2r)^2\ge0\). If \(s\le r\), then \(c_Q=0\). Sum \(4rw_Qc_Q\le w_Q|Q|\) over the rectangles and use the cell capacities. This applies to families and weights chosen using the entire input, including the family of all rectangles.

For \(r\ge2\), \(n\ge8r\), and \(t\ge1\), the exact threshold exceeds (3), since both branches defining \(D\) are at least \(\lfloor n(n-r)/(2(r+1))\rfloor\) and
\[
D_{r,t}(n)\ge\frac{7n^2}{24r}-1>\frac{n^2}{4r}.
\]
Use \(n-r\ge7n/8\), \(r+1\le3r/2\), and \(n^2/(24r)>1\). The synthesis card already includes the fractional ceiling and a gap estimate for the nested-floor threshold. The [integer multicover argument](rigidity-rectangle-multicover.md) works at both thresholds and also rules out strengthening this model to integral optimization over polynomially many rectangles. Stronger constraints on the change support, such as those in untouched-submatrix arguments, require separate analysis. [Synthesis card](https://opengoat.com/c/pnp/t/7066a03b6c246fb40c8045e4e3d89095c7441bd82bbeb7bec9dbef3e38767524.json) · [Alman and Liang, §1.3](https://arxiv.org/pdf/2502.19580)

The ceiling in (3) is asymptotically sharp for this style of certificate on uniform matrices when \(r\to\infty\) and \(2r\le n\). Give every \(2r\)-by-\(2r\) rectangle the same weight, the reciprocal of the number containing a given cell. The weights sum to \(n^2/(4r^2)\), and \(c_Q\ge r-d_Q\), where \(d_Q\) is the rank deficiency in the square submatrix. Each submatrix has \(\mathbb E(2^{d_Q}-1)=(2^{2r}-1)2^{-2r}<1\), by counting nonzero vectors in its kernel, so \(\mathbb E d_Q<1\). The average deficiency is at most \(\sqrt r\) with probability at least \(1-r^{-1/2}\) by Markov's inequality. These weights therefore reach at least \((1-r^{-1/2})n^2/(4r)\) on this event. The argument allows all rectangles without a runtime constraint.

## Lean verification

Lean checks the syndrome implication, the sum of changes forced by a quota of columns outside the small-syndrome set, the single-rectangle rank-excess bound, and the fractional packing bound from per-cell capacities. The character calculation, binomial estimate, probabilistic bounds, and exact threshold comparison above are written proofs. [Lean source](SyndromeRigidityCertificate.lean) · [Axiom audit](syndrome-rigidity-certificate-audit.log)
