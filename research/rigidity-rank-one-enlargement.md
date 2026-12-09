# Parity certificates and rank-one enlargements

Let \(A+V\) be a nonempty affine space of binary \(n\)-by-\(n\) matrices. Suppose each matrix in it is at Hamming distance greater than \(D\) from every matrix of rank at most \(r<n\), where \(D\) is a nonnegative integer. Write \(c=\operatorname{codim} V\). For every integer \(0\le h\le r\),
\[
 \sqrt c\ \ge\ \frac{h}{2\sqrt 2} + \sqrt{D+\binom{r-h+2}{2}}.
\tag{1}
\]
This applies to every accepting transcript of a sound adaptive parity-query algorithm. The parity answers on that path impose affine constraints, and only independent answers count toward \(c\). A disjunction of \(s\) affine conditions with the same soundness requirement accepts uniform mass at most \(s\,2^{-L}\), with \(L\) the ceiling of the largest squared right side of (1).

## Evaluation on the two sides of a matrix space

Let \(X,Y\) be finite-dimensional spaces over \(\mathbb F_2\) and \(W\le\operatorname{Hom}(X,Y)\). For \(x\in X\) write \(Wx=\{Mx:M\in W\}\). For \(z\in Y^*\) write \(zW=\{zM:M\in W\}\). Define \(a=\max_x\dim(Wx)\) and \(b=\max_z\dim(zW)\).

We show \(\dim W\le 2ab\) by induction on \(a\), allowing arbitrary finite-dimensional \(X,Y\). If \(a=0\) then \(W=0\). Choose \(x\) attaining \(a\), set \(S=Wx\), and let \(W_0=\{M\in W:Mx=0\}\), of codimension \(a\) in \(W\). Let \(W'\) be the image of \(W_0\) under postcomposition with \(Y\to Y/S\).

For any \(y\in X\), put \(U=W_0y\). The evaluations on all of \(W\) at \(y\) and at \(x+y\) both have image containing \(U\), since the evaluations agree on \(W_0\). After projection to \(Y/U\) each has rank at most \(a-\dim U\). Their difference is evaluation at \(x\) projected to \(Y/U\), of rank \(a-\dim(S\cap U)\). Subadditivity of rank gives
\[
 a-\dim(S\cap U)\le 2(a-\dim U).
\]
Consequently \(2\dim((S+U)/S)\le a-\dim(S\cap U)\le a\). The input-side evaluation ranks of \(W'\) are at most \(\lfloor a/2\rfloor\). Its output-side evaluations come from functionals on \(Y\) vanishing on \(S\), so their ranks are at most \(b\).

The kernel of \(W_0\to W'\) consists of maps with image in \(S\). Take a basis of \(S^*\) and extend its \(a\) functionals to \(z_i\in Y^*\). These give an injective coordinate list on the kernel. Each space \(z_iW\) contains a functional nonzero at \(x\), since \(z_i|_S\ne0\) and \(S=Wx\). Within \(W_0\) its image consists of functionals vanishing at \(x\), so each coordinate has dimension at most \(b-1\). Combining the two kernels and the inductive estimate gives
\[
 \dim W\le a+a(b-1)+\dim W'\le ab+2\lfloor a/2\rfloor b\le 2ab.
\]

## Thickening the accepting transcript

Take \(W=V^\perp\) in the nondegenerate entrywise pairing. Its dimension is \(c\). For fixed \(x\), the subspace \(\{u x^{\mathsf T}:u\in\mathbb F_2^n\}\) contributes \(\dim(Wx)\) independent dimensions modulo \(V\), since the annihilator after adding it is the kernel of evaluation at \(x\) inside \(W\). A fixed left vector gives the analogous gain \(\dim(zW)\). Thus some subspace composed of matrices of rank at most one lowers codimension by at least \(\sqrt{c/2}\).

Repeat this choice \(h\) times on the successive translation spaces. After \(i\) choices, every matrix in the enlargement is farther than \(D\) from matrices of rank at most \(r-i\). Otherwise subtract the same sum from the nearby low-rank matrix and from the enlarged matrix. The sum of the added matrices has rank at most \(i\), so this would give a counterexample in the original affine space. In particular the enlargement misses zero and its codimension \(c_i\) is positive. Each step gives
\[
 \sqrt{c_i}-\sqrt{c_{i+1}}
 =\frac{c_i-c_{i+1}}{\sqrt{c_i}+\sqrt{c_{i+1}}}
 \ge\frac{\sqrt{c_i/2}}{2\sqrt{c_i}}.
\]

The quotient by the enlarged translation space is spanned by the coordinate unit matrices. If \(c_h\le D\), adding a quotient basis of at most \(D\) such units obtains the entire matrix space, a contradiction. Add exactly \(D\) independent coordinate directions. Their span changes at most \(D\) cells, so the new affine space consists of matrices of rank at least \(r-h+1\). The affine minimum-rank theorem now gives codimension at least \(\binom{r-h+2}{2}\). This is the arbitrary-field bound in Theorem 1 of de Seguins Pazzis, which cites independent proofs by Quinlan and the author. Its equality classification has separate hypotheses. [Affine minimum-rank theorem](https://arxiv.org/abs/1102.4027)

Thus \(c_h\ge D+\binom{r-h+2}{2}\). Summing the square-root decreases proves (1). The \(h=0\) robustness step, with the affine minimum-rank estimate supplied as a hypothesis, is [checked in Lean](RigidityMidBarriers.lean). The two-sided evaluation inequality and its iteration are proved above.

## An admissible superlogarithmic example

Take \(r=\lfloor n^{1/3}\rfloor\) and \(t=1\), so \(8r\le n\) for all sufficiently large \(n\). Both rounding conventions for the Desk threshold here have \(D=\Theta(n^{5/3})\). At \(h=r\), (1) yields
\[
 c\ \ge\ D+1+\frac{r\sqrt{D+1}}{\sqrt 2}+\frac{r^2}{8}
 = D+\Omega(n^{7/6}).
\]
The direct coordinate enlargement gives \(D+\binom{r+2}{2}=D+\Theta(n^{2/3})\). The additional gain uses full rank-one subspaces selected from the annihilator of each accepting transcript. At the full \(n^2\)-bit input budget this bound leaves polynomial-time tests possible. [Desk question](https://opengoat.com/c/pnp/t/ac6e84701d03a6a4dee15f58691d1525ae8c53b8149eb87a0b02a8a06615474b.json)
