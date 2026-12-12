# Exponential lower bounds with a symmetric channel on a diagonal

Let \(F\) on \(n\) Boolean bits be either the indicator of the all-zero input or \(g(|x|)\) for a fixed nonconstant Boolean function \(g\) of period \(q\) coprime to six. Suppose
\[
   F(x)=A(x)\oplus B(x),
\]
where \(A\) is a Boolean sum of \(s_2\) ternary atoms over \(\mathbb F_4\) and \(B\) is Boolean with at most \(s_3\) binary sign frequencies over \(\mathbb F_3\). If at least one channel is invariant under every permutation of the \(n\) coordinates, then \(\max(s_2,s_3)\ge 2^{\Omega_q(n)}\). The constant in the singleton case is absolute. For a symmetric target the two channel symmetries are equivalent.

The periodic-weight result applies to two-party inner product if the channel symmetry holds on a large diagonal projection. On \(N\) operand pairs choose \(n\) positions, identify \(x_i=y_i\) there, and fix the other pairs. The target becomes a shifted periodic weight function of the \(n\) free bits. A modular atom remains an atom after this projection. No symmetry away from this projection is needed.

## Sparse symmetric Walsh spectra have short periods on even weights

Use the unique expansion of \(B\) in binary signs over \(\mathbb F_3\). Uniqueness holds because the character matrix has invertible square \(2^n I\), with \(2\) a unit in this field. Symmetry makes the coefficient constant on each level of frequencies of equal Hamming weight. If
\[
  s_3 < \binom n{k+1}
\]
for \(0\le k<n/2-1\), every supported level has weight at most \(k\) or at least \(n-k\). In fact each supported middle level alone has at least \(\binom n{k+1}\) frequencies.

The sum of all sign characters of level \(j\) is the function of \(w=|x|\) given by
\[
  \sum_{\ell=0}^j (-2)^\ell
       \binom{n-\ell}{j-\ell}\binom w\ell.
\]
Expand each product of \(1-2x_i\) and group the monomials of size \(\ell\). The level \(n-j\) sum equals the level \(j\) sum times \((-1)^w\), by taking complements of frequency supports. Thus \(B(x)=P(w)+(-1)^w Q(w)\) over \(\mathbb F_3\), where \(P,Q\) are linear combinations of \(\binom w\ell\) for \(\ell\le k\).

Set \(h=\lfloor n/2\rfloor\) and copy each of \(h\) new Boolean bits into a distinct pair of old coordinates, setting a leftover coordinate to zero. This gives even weight \(w=2|z|\). Let \(M\) be the smallest power of three exceeding \(k\). By Lucas' theorem each \(\binom w\ell\bmod3\) with \(\ell<M\) is periodic in \(w\bmod M\). Hence the restricted \(B\) is a Boolean function of \(|z|\bmod M\). Its Boolean value can now be lifted to \(\mathbb F_4\) with the same period. The restriction keeps \(A\) a sum of at most \(s_2\) ternary atoms.

## A separate root forces a large tensor probe support

Extend \(\mathbb F_4\) to contain the \(M\)-th roots of unity, and the \(q\)-th roots for the periodic target. View the restricted \(B\) as a linear combination of exponentials \(\lambda^{|z|}\) with \(\lambda^M=1\). In the singleton case the restricted target is \(0^{|z|}\), where \(0^0=1\). This adds a nonzero coefficient at \(\lambda=0\) in \(A=F+B\) over characteristic two. In the periodic case, the restricted target \(g(2|z|)\) is nonconstant and still has period \(q\), because \(\gcd(2,q)=1\). It has a nonzero coefficient at a nontrivial \(q\)-th root \(\lambda\). This root is distinct from the \(M\)-th roots because \(\gcd(q,M)=1\). Thus the expansion of \(A\) has a nonzero coefficient at a root parameter \(\lambda_*\) outside the ternary roots, in both cases.

Let \(u\) be the number of distinct parameters used in this expansion, so \(u\le M+1\) in the singleton case and \(u\le M+q-1\) in the periodic case. Use \(u-1\) reserved probe coordinates and suppose \(h\ge u-1\). For a probe \(\tau\in(\mathbb Z/3\mathbb Z)^h\), the transform \(L_\tau\) from the [periodic-weight atom bound](observation-fibre-cut-lower.md#a-periodic-weight-atom-bound) sends each exponential with parameter \(\lambda\) to \(\prod_i(\lambda-\omega^{\tau_i})\), where \(\omega\) is the primitive ternary root. Fix the probes in the other \(h-u+1\) coordinates arbitrarily. The coefficient with parameter \(\lambda_*\) survives because every factor \(\lambda_*-\omega^{\tau_i}\) is nonzero. On the reserved coordinates the \(u\) remaining tensors \((\lambda-\omega^t)^{\otimes(u-1)}\) are independent by Vandermonde, including when one parameter is zero. Some extension of the fixed probes therefore has nonzero transform.

Every assignment of the \(h-u+1\) nonreserved coordinates must consequently be covered by some original ternary atom of \(A\). An atom can cover at most \(2^{h-u+1}\) of these assignments, since each of those coordinates must avoid the corresponding atom frequency for a nonzero transform. This gives \(s_2\ge(3/2)^{h-u+1}\).

Take \(k=\lfloor n/30\rfloor\) for sufficiently large \(n\). The middle-level alternative gives \(s_3\ge\binom n{k+1}=2^{\Omega(n)}\). Otherwise \(M\le3(k+1)\) and \(h-u+1\ge 2n/5-O_q(1)\), giving \(s_2=2^{\Omega(n)}\). Lean verifies the finite probe step for an arbitrary finite set of distinct parameters and a surviving one outside the probe roots. The symmetric Fourier expansion, Lucas period argument and circuit transfer are written proofs. [Lean](CrossOrderProbes.lean)

## A symmetric fibre in the common-support problem

Let \(A\) be an arbitrary sum of \(s_2\) ternary atoms in \(\mathbb F_4\) and \(B\) an arbitrary sum of \(s_3\) binary sign atoms in \(\mathbb F_3\). Suppose their supports intersect only at zero and both are nonzero there. If the support of \(B\) is symmetric, then
\[
   \max(s_2,s_3)\ge \exp\bigl(\Omega(\sqrt{n\log(n+2)})\bigr).
\]
This hypothesis constrains only one support. Neither \(A\) nor the values of \(B\) on its support need be symmetric.

The indicator \(B^2\) of the ternary support has at most \(s_3^2\) sign atoms, by expanding the square. If \(s_3^2<\binom n{k+1}\) for some \(k<n/2-1\), its symmetric weight sequence is periodic modulo \(2M\) by the preceding Walsh-level and Lucas arguments. Copy each new bit to a disjoint block of \(2M\) original coordinates and set leftovers to zero. Then \(B\) is everywhere nonzero on this restricted cube, since each weight is a multiple of \(2M\) and the fibre contains zero. The restriction of \(A\) is now a nonzero multiple of the indicator of zero on \(\lfloor n/(2M)\rfloor\) free bits. Each atom restriction is still a single ternary atom. The singleton has full tensor probe support, so
\[
   s_2\ge(3/2)^{\lfloor n/(2M)\rfloor}.
\]
For the joint bound choose \(k=\lfloor\sqrt{n/\log(n+2)}\rfloor\). If the middle-level alternative occurs, \(\binom n{k+1}\ge (n/(k+1))^{k+1}\) gives \(s_3\ge\exp(\Omega(\sqrt{n\log(n+2)}))\). Otherwise \(M\le3(k+1)\) gives this lower bound on \(s_2\). With \(s_3\) polynomial in \(n\), a sufficiently large fixed \(k\) suffices instead, and \(s_2\) is exponential in \(n\).

For an arbitrary accepting set in generalized depth-two MOD₆ computing the singleton, take the two residue fibres of the preactivation at zero. These intersect only there. The argument applies if the ternary fibre containing zero is symmetric, which includes a symmetric ternary preactivation. The polynomial normalization overhead preserves the stretched-exponential joint bound. The [prime-power digit construction](joint-atom-rank-frontier.md#two-limits) supplies symmetric common supports with \(2^{O(\sqrt n\log(n+2))}\) atoms on both sides, consistent with this bound. The XOR conclusion above is stronger because it uses an exact Boolean equality with the other channel on the full cube.

## Generalized MOD₆ cuts

For a generalized depth-two MOD₆ circuit with \(s\) bottom gates, the [coprime normal form](coprime-channel-normal-form.md) bounds the sizes of the atom sums above by \((n+s+2)^{O(1)}\). The ternary Boolean channel is a singleton test of the raw ternary sum and expands by a degree-two membership polynomial in that sum. If either raw Chinese remainder component is symmetric on the chosen diagonal of a two-party periodic target, its Boolean channel inherits the symmetry. The [arbitrary-mask normalization](robust-crt-mask-lower.md#density-of-a-single-residue-fibre) either already gives exponential size or supplies the canonical XOR form. Thus a diagonal on a constant fraction of the operand coordinates suffices for an exponential bound for every accepting set. For the singleton target the stated result applies to the canonical XOR form.

For example, on \(n\) operand pairs consider the permitted ternary component \(C(x,y)=1-[|x|+|y|\equiv 0\pmod M]\) for \(M=3^a\) growing as \(\Theta(\sqrt n)\). Lucas' formula gives \(\mathbb F_3\) multilinear degree at most \(M-1\), with equality by fixing all but \(M-1\) coordinates to zero. On that restriction the residue test is the indicator of zero. Hence its sign spectrum has all level-\((M-1)\) frequencies by symmetry and the triangular change from monomials to signs. Those frequencies project to all singleton coordinates on each operand when \(n\ge M-2\), so the two first-operand and second-operand spans are full. The whole sign sum has size at most \(\sum_{j=0}^{M-1}\binom{2n}{j}=2^{O(\sqrt n\log n)}\). This component can be realized by that many weighted parity tests. Its restriction to \(x=y\) is symmetric and still has native degree \(M-1\), since \(2\) is a unit modulo \(M\). The diagonal theorem reaches this regime with an exponential total gate bound while neither a fixed-degree hypothesis on this component nor a deficient operand span is available.

Use the [constant-width rank-one ordered graph](mixed-modulus-cut-lower.md#ordered-graphs-with-a-common-readout) and fix the lookup bits at \(z_j=g(j)\). Every coherent cut agrees with the two-party target at the common probe. Generalized modular observations are preserved by the diagonal projection. With the explicit binary cubic decoder the graph has \(O(n\log(n+2))\) description bits and \(O(n)\) address bits, and the transition decoder itself lies in generalized depth-two MOD₆. This gives \(2^{\Omega(n)}\) gates for exact cuts meeting the channel symmetry hypothesis.


## Detecting asymmetry in any small exact circuit

On the full diagonal let \(T(u)=(-1)^{B(u,u)}\) have \(M_3\) binary sign frequencies. Say that two positions are equivalent if their transposition preserves \(T\) on the full diagonal. This is an equivalence relation because conjugating two transpositions with a common point gives the transposition on the other two points. Every class admits all permutations of its positions. Fix the other coordinates to zero. The preceding symmetric-channel theorem implies that a class has size \(O_q(\log(s_2+M_3+2))\) in an exact representation of periodic inner product. For two positions in distinct classes the difference before and after transposing those positions is nonzero and has at most \(2M_3\) sign frequencies. Its support has uniform mass at least \(1/(2M_3)\) by the [single-field support bound](robust-crt-mask-lower.md#density-of-a-single-residue-fibre). Small exact circuits therefore require asymmetry detectable at inverse-polynomial probability on every pair from distinct classes.

Pago's lower bound for symmetric modular circuits concerns symmetry of the circuit graph. The property here is invariance of one Boolean residue test under permutations on a specified diagonal. [Pago, ICALP 2026](https://drops.dagstuhl.de/storage/00lipics/lipics-vol374-icalp2026/html/LIPIcs.ICALP.2026.187/LIPIcs.ICALP.2026.187.html)
