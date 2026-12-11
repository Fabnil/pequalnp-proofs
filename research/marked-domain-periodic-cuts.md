# Periodic lower bounds with one simple channel on a marked domain

Let \(q\ge 2\) be fixed and \(g:\mathbb Z_q\to\{0,1\}\) be nonconstant. The target is \(F(x,y)=g(\sum_{i=1}^n x_i y_i\bmod q)\) on independent uniform \(n\)-bit strings. A Young piece is a function of the counts on at most \(c\) blocks of a fixed partition of the first operand, and an arbitrary function of the second operand. A Young sum of width \(W\) is a sum of at most \(W\) such pieces over its specified field. The block limit \(c\) is fixed and the partition for each piece is fixed before the inputs are chosen.

Let \(E\) be a domain of uniform mass \(\mu>0\). Assume its indicator is a Young sum of width \(D\) over a fixed prime field \(\mathbb F_p\), with \(p\nmid q\). On \(E\), consider a classifier
\[
 C(x,y)=[G_{Q(x,y)}(x,y)\ne 0].
\]
Here \(Q\) is a fixed-length tuple of field values agreeing on \(E\) with polynomials of bounded total degree in the raw bits. The polynomial fields may differ and all have characteristic coprime to \(q\). For each profile \(a\) and label \(b\in\{0,1\}\) assume \([\, [G_a\ne0]=b\,]\), valued in \(\mathbb F_p\), is a Young sum of width \(J\). Equivalently one may assume this about \(G_a\) itself and increase \(J\) by a fixed power, by testing its value with \(G_a^{p-1}\) and \(1-G_a^{p-1}\).

There are positive constants \(c_0,c_1,K\), depending only on the fixed parameters, such that for all sufficiently large \(n\),
\[
 \log(J+D+2)+\log(1/\mu)\le c_0 n
 \quad\Longrightarrow\quad
 \Pr[C\ne F\mid E]\ \ge\ c_1(J+D+2)^{-K}\mu^K .
\]
In particular, if \(\log(D+2)+\log(1/\mu)\le c_0 n/2\), an exact classifier on \(E\) requires \(J=\exp(\Omega(n))\). There is a one-party version with \(F(x)=g(|x|\bmod q)\), assuming the pieces, including the indicator of \(E\), are periodic in their block counts with a fixed common period coprime to \(q\).

## Steering inside the domain

Take the fixed numbers \(L,w>0\) from the [prime-power Hamming slice construction](arbitrary-residue-cut-lower.md#constant-size-changes-that-preserve-low-degree-values) for the list of native-degree bounds and fields. On an \(L\)-switch Boolean cube, the restrictions of the low-degree polynomials have a common point \(z\) of weight \(w\) with the same profile as at the all-zero switch. The weight \(w\) is a unit modulo \(q\).

Use \(L\) disjoint chunks of first-operand coordinates of length
\[
 \lambda=\left\lceil A\big(\log(J+D+2)+\log(1/\mu)\big)\right\rceil+B .
\]
Constants \(A,B\) depend on the fixed parameters. In each chunk include all refinements of at most \(2^L\) partitions from the marker and profile indicators, restricted to that chunk. There are at most \((O(J+D+1))^{2^L}\) choices and each has at most \(c^{2^L}\) blocks. Indeed a product of pieces is a function of counts in the refinement and of the second operand. Fixing the first-operand bits outside the chunk changes only the count offsets. This also preserves a common period in the one-party case.

Tomar's one-sided lemma implies that a sum on this family, nonzero at a generic point, is also nonzero at a point of each prescribed local inner-product residue. Its admissible width is exponential in \(\lambda\) with a positive constant exponent for a fixed block count and \(q\). The genericity estimate bounds the bad mass by a fixed polynomial in the family size times \(\exp(-c'\lambda)\). Choose \(A,B\) such that the lemma applies and the probability that an unconditioned input fails genericity in any chunk is at most \(\mu/4\). The width and fixed positive exponents make this possible. The length condition holds by decreasing \(c_0\) so \(L\lambda\le n\) for large \(n\). The one-party statement uses the periodic version of the lemma with the genericity estimate for weight. [Tomar, Theorem 3.14, Lemma 3.15 and Lemma 3.42](https://arxiv.org/html/2612.00720v4#S3)

Assume the conditional error in \(E\) is at most \(1/4\). Then at least \(\mu/2\) of all inputs are generic in every chunk, in \(E\), and correct. Start at one such anchor \((x^*,y)\). Let \(a=Q(x^*,y)\), \(b=F(x^*,y)\), and \(r=\sum_i x_i^*y_i\bmod q\). Choose \(r'\) with \(g(r')=1-b\), and in each chunk prescribe a change of local residue by the same \(u=w^{-1}(r'-r)\).

Set \(H=1_E[\, [G_a\ne0]=b\,]\). It is one at the anchor. At step \(j\) multiply the \(2^{j-1}\) restrictions of \(H\) at all choices of the previous chunk changes, with the current chunk still free. Evaluating this product at the anchor bits of the current chunk gives one, since each earlier corner has \(H=1\). The current unchanged local input is generic for the fixed partition family. The one-sided lemma finds a new setting with the prescribed residue where the product stays nonzero. Thus every enlarged corner again has \(H=1\). In particular, every corner stays in \(E\). This is why the degree equations only need to hold on the marked domain.

With the final choices fixed, every raw bit as a function of the switches is a constant, a switch, or its complement. The native degrees are bounded after this substitution. Select the weight-\(w\) corner with profile \(a\). Its target residue is \(r+wu=r'\), and \(H=1\) says its classifier value is \(b\). Thus it is an error in \(E\) with the same second operand and the same first-operand bits outside the chunks. Each such error has at most \(2^{L\lambda}\) possible anchors. The conditional error is at least \(2^{-L\lambda-1}\), which gives the bound. The case of conditional error greater than \(1/4\) can be included by reducing \(c_1\). The anchor can have either target label. The proof requires no lower bound on the mass of an individual target residue inside \(E\).

## Application to generalized MOD₆

For a weighted sum of \(s\) generalized MOD₆ bottom bits with arbitrary top mask, one can take either CRT coordinate as \(Q\). Suppose the chosen coordinate agrees with a polynomial of fixed degree over its native field on a nonempty intersection \(E\) of affine equations over the other field \(\mathbb F_p\), where \(p=2\) or \(3\). Take \(q\) coprime to six. The other coordinate, restricted to any profile of \(Q\), is tested by an arbitrary function of one residue in \(\mathbb F_p\). This membership function has degree at most \(p-1\) in the bottom bits over \(\mathbb F_p\). Each monomial groups first-operand coordinates by their fixed coefficient tuple and is a Young piece with a bounded number of blocks. Hence \(J\le O((s+1)^{p-1})\), for either label.

If the affine-system rank is \(r\) and \(N=2n\) is the total input count, the marker is a product of \(r\) indicators \(1-(L-\beta)^{p-1}\). After Boolean multilinearization it has degree at most \(v=(p-1)r\). Each monomial in the first operand tests the maximal count on its support, using at most two blocks, so
\[
 D\le \sum_{j\le v}\binom Nj .
\]
A nonzero degree-\(v\) multilinear polynomial on Boolean inputs has support density at least \(2^{-v}\). Fix all bits outside one maximal-degree monomial, and its coefficient survives every such fixing. The restricted polynomial represents a nonzero function on its selected Boolean variables by multilinear interpolation, so there is at least one nonzero evaluation per fixing. This shows \(\mu\ge 2^{-v}\); in particular the argument does not assume uniform distribution of a ternary linear map on Boolean inputs.

For the one-party theorem, expand each raw bit into a linear combination of \(1\) and \(\zeta^{x_i}\) for a fixed prime-order root of unity \(\zeta\) of order coprime to \(p,q\) in an extension of \(\mathbb F_p\). A linear functional fixing \(1\) descends the sum back to \(\mathbb F_p\) while preserving periodicity of each piece. This costs at most \(2^v\) terms per monomial. Combining periods preserves coprimality to \(q\). Use \(N=n\) in the resulting bound.

The entropy estimate for these binomial sums shows that \(r\le\delta n\) for a sufficiently small fixed \(\delta>0\) makes \(\log(D+2)+\log(1/\mu)\le c_0 n/2\). This gives an exponential exact lower bound with arbitrary top accepting sets. The low-degree agreement concerns one coordinate on \(E\), and both global observation matrices may have full rank. If all the binary observations of gates contributing to the ternary coordinate become fixed on \(E\), its remaining polynomial degree is at most two. The semantic agreement condition also permits cancellations on \(E\) among gates whose binary observations have unrestricted rank.

## Full ranks in all cells of fixed orbit dimension are possible

Write \(\chi_v(z)=(-1)^{v\cdot z}\) over \(\mathbb F_3\), let \(w=e_1\), and put
\[
 Q(z)=\chi_w(z)+(1-\chi_w(z))\sum_{j=1}^m\chi_{v_j}(z).
\]
On the hyperplane \(E=\{z_1=0\}\) this is identically \(1\). Choose \(m=C_k N\) independent uniform \(v_j\) with first coordinate zero. With probability tending to one these vectors are distinct and nonzero. Their atoms generate the effective frequencies \(v_j,v_j+w\) with nonzero coefficients in \(Q\). For any cell \(\Gamma\) of any orbit partition by at most \(k\) independent binary directions, and any affine hyperplane \(H\) of \(\Gamma\), at least a \(2^{-k-1}\) fraction of \(v\) with first coordinate zero have \(v\) or \(v+w\) in \(\Gamma\setminus H\). In fact \(|\Gamma\setminus H|\ge 2^{N-k-1}\), and the folding map onto first-coordinate-zero vectors has fibres of size two. There are at most \(2^{O_k(N)}\) pairs \((\Gamma,H)\), so large enough \(C_k\) ensures every cell has its full affine frequency rank by a union bound. The same choice can include a frequency of weight \(\Omega(N)\), hence \(Q\) has native degree \(\Omega(N)\). The highest-degree nonzero Walsh frequency contributes a highest-degree multilinear monomial at its support.

The sum \(Q\) has \(O_k(N)\) effective Walsh atoms and may be implemented as the ternary preactivation using generalized MOD₂ bottom gates. The binary component may independently be \([\sum_i z_i\equiv0\bmod3]\oplus\bigoplus_i z_i\), using one generalized MOD₃ gate and \(N\) literal gates. Its ternary observation normals can have full rank. Its raw degree in characteristic two is at least \(N-1\) for \(N\ge4\): the coefficient of a monomial of size \(t>1\) is one whenever \(3\nmid t\), by expanding \((1+\omega)^t+(1+\omega^2)^t\) in \(\mathbb F_4\). Thus simple channel hypotheses can hold on a marked domain even with high global degrees and full ranks in the orbit cells of the preceding [parallelogram](parallelogram-channel-lower.md) and [dense shift](dense-shift-block-readout.md) conditions.

## Transfer to a common readout

Use the [fixed-width safe ordered graph and literal probe](mixed-modulus-cut-lower.md#ordered-graphs-with-a-common-readout) for the periodic target \(g(\sum_i x_i y_i)\). Every coherent cut on that probe gives \(F\): a positive probe is reached from an allowed start, and a negative probe leads to a taboo terminal. Domain \(E\) is imposed on the circuit model on the probe, with no change to the graph or address. The lower bound applies to exact cuts, as well as to their predictors under the probe distribution conditioned on \(E\). The characteristic-two transition decoder has \(O(n)\) indexed monomials in an \(O(n\log(n+2))\)-bit description, as in the [quadratic phase construction](quadratic-modular-phase-lower.md).

Lean verifies the finite cube induction that preserves a given predicate at every corner, and the sum of equal increments over the selected switches. The one-sided estimate and the quantitative consequences are written proofs. [Lean](MarkedDomainSteering.lean) · [Axiom audit](marked-domain-steering-audit.log)
