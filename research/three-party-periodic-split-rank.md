# A characteristic-split rank bound for three-party modular inner product

Fix an odd prime \(p\), an integer \(q\ge 3\) with \(\gcd(q,2p)=1\), and a nonconstant function \(g:\mathbb Z_q\to\{0,1\}\). On three \(n\)-bit strings define
\[
  F(x,y,z)=g\left(\sum_{i=1}^n x_i y_i z_i\bmod q\right).
\]
Suppose \(F=A\oplus B\) with Boolean functions \(A,B\), and put \(T=(-1)^B\) over \(\mathbb F_p\). Let \(r\) be the rank of the \(x\mid(y,z)\) matrix of \(A\) over \(\mathbb F_2\), and \(R\) the rank of the \(y\mid(x,z)\) matrix of \(T\) over \(\mathbb F_p\). For all sufficiently large \(n\),
\[
  (r+n)\log_2(R+1)\ge c_q n^2.
\]
In particular, a family that bounds both ranks by \((n+s)^{O(1)}\) and bounds the characteristic-two rank by \(O(s)\) requires \(s=\Omega_q(n^2/\log(n+2))\). The rank hypothesis uses two different flattenings of the three-party table.

## Cancel a short relation on the first party

Write \(d=\lfloor n/2\rfloor\) and \(m=n-d\), and take the \(2^d\) rows of \(A\) with \(x=(u,1^m)\), \(u\in\{0,1\}^d\). Their vectors live in a space with at most \(2^r\) points. We may suppose \(r\le n^2\). For \(k=\lceil 2(r+1)/d\rceil\) and large \(n\), \(k\le 2^{d/2}\), so
\[
  \binom{2^d}{k}\ge (2^d/k)^k\ge 2^{kd/2}>2^r.
\]
Two distinct \(k\)-subsets of rows have the same sum over \(\mathbb F_2\). Their symmetric difference is a nonempty set \(H\), with \(|H|\le2k\), whose row sum is zero for every \((y,z)\).

Fix the first \(d\) bits of \(z\) to one, and write the first \(d\) bits of \(y\) as \(v\). The target parity on the selected rows is the function
\[
  h_v(w)=\bigoplus_{u\in H}g(u\cdot v+w),\qquad
  w=\sum_{i=d+1}^n y_i z_i\bmod q.
\]
For at least one Boolean \(v\), this is nonconstant in \(w\). To see this, put \(g\) in a characteristic-two field containing the \(q\)-th roots of unity. Take a nontrivial \(q\)-th root \(\rho\) at which the Fourier coefficient of \(g\) is nonzero. The coefficient of \(h_v\) at the same root is multiplied by \(\sum_{u\in H}\rho^{u\cdot v}\). The one-coordinate vectors \((1,1)\) and \((1,\rho)\) are independent, so their tensor products are independent. The sum indexed by \(H\) therefore has a nonzero value on the Boolean cube. [Lean, finite tensor step](CrossOrderProbes.lean)

## Apply rank in the second characteristic

Fix a separating \(v\) and leave the last \(m\) bits of both \(y\) and \(z\) free. The zero sum of the selected \(A\)-rows implies
\[
  (-1)^{h_v(w)}=\prod_{u\in H} T((u,1^m),(v,y''),(1^d,z'')).
\]
Each factor on the right is a submatrix of the \(y\mid(x,z)\) flattening of \(T\), with rank at most \(R\). Their entrywise product has rank at most \(R^{|H|}\). This follows by multiplying their rank-one decompositions.

For any nonconstant \(f:\mathbb Z_q\to\mathbb F_p\), the matrix \(M_f(y'',z'')=f(y''\cdot z'')\) on two \(m\)-bit strings has rank at least \(c_q 2^m\) for large \(m\). Indeed, extend the field to split the \(q\)-th roots and write \(f(w)=\sum_\lambda a_\lambda\lambda^w\). The factorization
\[
  M_f=U\,\operatorname{diag}(b_{|I|}: I\subseteq [m])\,U^{\mathsf T},
  \qquad
  U_{y'',I}=\prod_{i\in I} y''_i,
  \qquad
  b_j=\sum_\lambda a_\lambda(\lambda-1)^j
\]
comes from expanding \(\lambda^{y''\cdot z''}\). The incidence matrix \(U\) is invertible by inclusion ordering. On indices \(j\ge 1\), a nonzero \(b_j\) appears in every interval of \(q-1\) consecutive indices. Otherwise a Vandermonde system on the distinct nonzero numbers \(\lambda-1\), \(\lambda\ne 1\), would set all nonconstant coefficients to zero. Inside \([m/3,2m/3]\), the ratios of adjacent binomial coefficients stay bounded above and below. Partition that interval into consecutive buckets of size \(q-1\). The complete buckets include the entire interval \([0.4m,0.6m]\) for large \(m\), and each retains at least a constant fraction of its binomial mass in nonzero \(b_j\). Summing the retained mass gives the rank bound. Extension of the field preserves rank.

Apply this to the nonconstant sign function \(f(w)=(-1)^{h_v(w)}\). It gives \(R^{2k}\ge c_q2^m\), so \((1+r/d)\log_2(R+1)=\Omega_q(m)\). Taking \(d,m\) as above proves the claim. The case \(r>n^2\) follows because a sign matrix is nonzero and hence \(R\ge1\).

[Lean](ShortRowCancellation.lean) checks the finite short relation and signed cancellation. [Lean](CrossOrderProbes.lean) checks the separating probe. The periodic Fourier expansion, matrix rank computation and asymptotic estimates are written proofs.
