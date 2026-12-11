# A lower bound for arbitrary accepting sets on periodic inner product

Fix an odd prime \(p\), an exponent \(e\ge1\), and \(q\ge3\) coprime to \(2p\). Let \(F(x,y)=g(\langle x,y\rangle\bmod q)\) on two \(n\)-bit strings, with \(g:\mathbb Z_q\to\{0,1\}\) nonconstant. The top gate tests an arbitrary subset of the residues modulo \(2p^e\) on a weighted sum of \(s\) Boolean bottom gates. Gate \(j\) depends on \(y\) arbitrarily and reads \(x\) through \(\sum_i a_{j,i}x_i\) in an abelian group. Its coefficients take at most \(c\) distinct values for a fixed constant \(c\). A fixed tuple of observations can be bundled in a product group.

Let \(D\) be the sum over gates of the numbers of attainable \(x\)-observations. Take \(d=\lfloor n/2\rfloor\) prefix coordinates of \(x\). Suppose that on a set \(G\subseteq\{0,1\}^d\) of density at least \(3/4\), the sum of the numbers of attainable prefix observations is at most \(K\). There are constants \(\gamma,C>0\) depending on \(p,e,q,c\) such that for sufficiently large \(n\), if \(U=(1+K/n)\log(D+2)\le\gamma n\), the uniform error is at least
\[
  \exp(-CU).
\]
For fixed-modulus bottom gates this gives \(\Omega(n^2/\log(n+2))\) bottom gates for exact computation. With one bounded-weight integer observation per gate it gives \(\Omega(n^{3/2}/\log^{3/2}(n+2))\) gates even for nonperiodic count functions, and a nearly quadratic wire lower bound.

## Complementary rows

First suppose the circuit output is \(A\oplus B\), where \(A\) is the residue modulo two of the integer sum and \(B\) is a Boolean function of the residue modulo \(p^e\). Write \(T=(-1)^B\) over \(\mathbb F_p\). Write \(x=(u,x'')\) and \(y=(v,y'')\) with \(d\)-bit prefixes \(u,v\).

For each gate record the one-hot indicator of its prefix observation class on \(G\). The concatenated vector, padded if needed, has length \(K+1\) including a constant coordinate. A zero sum of these vectors in characteristic two cancels the sum of \(A((u,x''),y)\) for every common suffix \(x''\) and every \(y\), since the suffix contributes a fixed additive offset to each observation.

If the total uniform error is \(\epsilon\), at least \(3/4\) of all prefixes have conditional error at most \(4\epsilon\) on \((x'',y)\). Their intersection with \(G\) has size at least \(2^{d-1}\). For \(k=\lceil3(K+2)/(d-1)\rceil\), there are more than \(2^{K+1}\) subsets of size \(k\) in this intersection for sufficiently large \(n\). In fact \(K=O(n^2)\), \(k=O(n)\) and \(\binom{2^{d-1}}{k}\ge(2^{d-1}/k)^k\). The symmetric difference of two equal-sum subsets gives a nonempty set \(H\) of \(t\le2k=O(1+K/n)\) good prefixes whose vectors sum to zero. [Lean cancellation](ShortRowCancellation.lean) · [Axiom audit](short-row-cancellation-audit.log)

## Fix a probe and a restriction where all chosen rows are exact

Let \(v\) be the \(d\)-bit prefix of \(y\). On the selected prefixes the parity of the target functions is \(h_v(\langle x'',y''\rangle)\), with
\[
 h_v(w)=\bigoplus_{u\in H}g(u\cdot v+w).
\]
For a nontrivial Fourier character \(\rho\) where \(g\) has a nonzero coefficient in characteristic two, the corresponding coefficient of \(h_v\) is multiplied by \(P(v)=\sum_{u\in H}\rho^{u\cdot v}\). The Boolean product-character tensor is invertible because its local matrix has rows \((1,1)\) and \((1,\rho)\). In particular \(P\) is nonzero. The single-field atom support bound gives a set of separating \(v\) with density at least \(t^{-O_q(1)}\), on which \(h_v\) is nonconstant. [Lean separating probe](CrossOrderProbes.lean) · [Atom support estimate](robust-crt-mask-lower.md#density-of-a-single-residue-fibre)

The mass on uniform \((x'',y)\) of the union of errors for the selected prefixes is at most \(4t\epsilon\). Thus some separating \(v\) has conditional union-error mass at most \(4t^{O_q(1)}\epsilon\). Retain \(m\) pairs of suffix coordinates and set all remaining suffix bits uniformly to constants on both sides. The expected number of error points in the restricted matrix is at most \(2^{2m+2}t^{O_q(1)}\epsilon\). If it is less than one, there is a fixing with zero errors on the selected prefixes. The target parity on that restriction is a translate of \(h_v\) applied to inner product on \(m\) pairs, and remains nonconstant as a periodic weight predicate.

Every factor \(T((u,x''),(v,y''))\) has rank at most \((1+D)^{p^e-1}\) over \(\mathbb F_p\). A bottom bit has rank at most its number of observations by grouping the rows. The sign of the odd residue test is a polynomial of degree at most \(p^e-1\) in the bottom bits. The rank bounds for its degree-\(i\) monomials sum to at most \(D^i\), since entrywise products multiply rank bounds. Exactness on the restriction gives
\[
  (-1)^{h_v(\langle x'',y''\rangle+a)}
  =\prod_{u\in H} T((u,x''),(v,y''))
\]
with all fixed suffix bits understood and with a fixed target offset \(a\). The left side has rank at least \(c_q 2^m\), by the binomial-weighted Vandermonde argument for a periodic inner-product matrix. The right side has rank at most \((1+D)^{(p^e-1)t}\). [Periodic rank estimate](three-party-periodic-split-rank.md#apply-rank-in-the-second-characteristic)

Choose \(m\) just above \((p^e-1)t\log_2(1+D)+O_q(1)\), with the additive constant large enough to contradict the rank inequality. This is \(O(U)\) and fits inside the suffix by choosing \(\gamma\) small. The expected-error condition therefore fails, giving error at least \(\exp(-C_0 U)\) in the complementary-row case.

## Arbitrary accepting masks

Write the mask as a table indexed by \(\mathbb Z_2\times\mathbb Z_{p^e}\), and delete constant slices as in the CRT deletion argument. Use at most \(L=2+p^e\) fresh chunks of length \(\lambda\). A monomial in the polynomial for a component-residue indicator groups coordinates by the coefficient tuples of its gates. The monomial depends only on those counts and on \(y\). The family of partitions in each chunk has polynomial size in \(s+2\) and a constant number of blocks. For sufficiently large \(\lambda\ge C_4\log(s+2)\), the genericity failure probability is at most
\[
  \eta=C_5(s+2)^{C_5}e^{-c_5\lambda}.
\]
The CRT profile leaves the final product on at most \(\eta+2^{L\lambda}\epsilon\) of inputs. [CRT deletion](robust-crt-mask-lower.md#moving-along-the-deletion-order) · [Tomar, Theorem 3.14 and Lemma 3.15](https://arxiv.org/html/2612.00720v4#S3.Thmtheorem3.14)

If the final product is empty, the bound on this probability already gives \(\epsilon\ge(1-\eta)2^{-L\lambda}\). Otherwise every remaining slice has both labels, so the binary coordinate has both values and the two remaining rows are complementary. Extend the mask there to a complementary-row mask on every residue modulo \(p^e\). Keeping the same preactivation, the extended circuit has error at most \(\eta+(1+2^{L\lambda})\epsilon\).

Take \(\lambda=\lceil C_6 U\rceil\). As \(s\le D\), a sufficiently large \(C_6\) makes \(\eta\) smaller than half the error floor from the complementary-row case. The chunks fit upon reducing \(\gamma\) again. Both cases give \(\epsilon\ge\exp(-CU)\).

## Gate size, wires, and forced cuts

For fixed modular bottom observations take \(G\) equal to the whole prefix cube. Then \(D,K=O(s)\) and we obtain error at least \(\exp[-O((1+s/n)\log(s+2))]\) throughout \(s\le c_0 n^2/\log(n+2)\). At linear size the error floor is inverse-polynomial.

For one integer observation with \(|a_{j,i}|\le W\) fixed, Hoeffding's inequality puts each prefix observation in an integer window of length \(O_W(\sqrt{n\log(s+2)})\) with failure probability at most \(1/(4(s+1))\). Take \(G\) to be the intersection of these windows. Then \(K=O_W(s\sqrt{n\log(s+2)})\) and \(D=O_W(s(n+1))\). This rules out exact circuits of size below a sufficiently small multiple of \(n^{3/2}/\log^{3/2}(n+2)\). For wires, take \(G\) to be the whole cube, \(K\le D\), and \(D\le s+\sum_{j,i}|a_{j,i}|\). The error floor rules out \(D\) below a small constant times \(n^2/\log(n+2)\). Bounded \(W\) therefore gives the same estimate for the wires incident from \(x\) plus the bottom-to-top wires.

Use the [constant-width rank-one ordered graph](mixed-modulus-cut-lower.md#ordered-graphs-with-a-common-readout) with lookup bits fixed to \(z_j=[j\bmod 5=0]\). Every exact coherent cut at the shared literal probe computes \(F\). This gives \(\Omega(n^2/\log n)\) bottom gates for generalized depth-two MOD₆ cuts with arbitrary top masks and input multiplicities. The forced query has constant-density acceptance and rejection, and the cubic transition decoder lies in the same basis. The description uses \(O(n\log(n+2))\) bits and probe addresses have \(O(n)\) bits. The [previous equality bound](unrestricted-mod-six-cut-floor.md) used a co-diagonal matrix. The row cancellation here retains a periodic inner-product matrix in the odd characteristic.

Lean checks the short zero-sum argument, its signed cancellation for all specializations, and the separating probe. The rank and probability estimates and circuit transfers are written proofs. A [shared modular channel](shared-modular-product-rank.md) attains the rank product on disjoint blocks, so a better general bound will need further constraints from the target.
