# A coprime-channel normal form for depth-two modular circuits

Fix the top modulus \(m\) and a finite set of bottom moduli. A bottom gate tests an arbitrary subset of residues of an integer affine form in \(n\) Boolean inputs. The top tests an arbitrary subset of residues of a weighted sum of these gates modulo \(m\). If the circuit has \(s\) bottom gates, there is a circuit with \(s(n+1)^{O(1)}\) bottom gates that gives exactly the same weighted sum modulo \(m\) at every Boolean input. For every prime-power component \(p^a\parallel m\), all the bottom gates that contribute to that component can be taken to have modulus coprime to \(p\). Each new bottom gate contributes to only one component. The exponents and constants depend only on the fixed moduli. When \(m=6\) and the original bottom modulus is \(6\), the binary component uses only MOD₃ gates and the ternary component uses only MOD₂ gates. The bounds on their numbers are respectively \(O((n+1)s)\) and \(O((n+1)^2s)\).

## Spanning a fixed coprime observation space

Let \(R\) be a commutative ring in which the fixed integer \(c\ge2\) is a unit. For every positive integer \(k\), consider the functions on \(V=(\mathbb Z/c\mathbb Z)^k\) that test an affine linear form modulo \(c\). These functions span all \(R\)-valued functions on \(V\) over \(R\). Here is an expression for the indicator of zero.
\[
c^{-k}\sum_{v\in V}\sum_{e\mid c}\mu(c/e)[v\mathbin{\cdot}z=e\pmod c].
\]
For fixed \(z\) put \(g=\gcd(c,z_1,\ldots,z_k)\), using integer representatives. The image of \(v\mapsto v\mathbin{\cdot}z\) is the set of multiples of \(g\) modulo \(c\), and each point in the image has \(c^{k-1}g\) preimages. The inner sum after exchanging the finite sums is then a multiple of \(\sum_{e\mid c,\ g\mid e}\mu(c/e)=[g=c]\). If \(g=c\), every \(v\) gives zero and the expression is one. Translates give all point indicators. This span argument does not require roots of unity in \(R\).

## The prime-power component

Take one bottom gate with modulus \(d=p^b c\), where \(c\) is coprime to \(p\). Write its Boolean value as a sum over its accepted pairs of residues in \(\mathbb Z/p^b\mathbb Z\times\mathbb Z/c\mathbb Z\). The summand for a pair is the product of a prime-power indicator and a coprime indicator. They are evaluated on the same affine form.

Over \(\mathbb F_p\), the prime-power indicator has degree at most \(p^b-1\) in the raw Boolean inputs. Reduce all coefficients of the affine form to nonnegative representatives. On the Boolean cube the coefficient of \(T^{p^j}\) in
\[
(1+T)^{a_0}\prod_i \bigl(1+x_i((1+T)^{a_i}-1)\bigr)
\]
is its base-\(p\) digit \(j\), by Lucas' theorem. Its degree is at most \(p^j\) in the input bits. Test each digit with \(1-(D_j-u_j)^{p-1}\) and multiply. For \(b=0\) the indicator is one. To view this as an exact Boolean-valued polynomial over \(R=\mathbb Z/p^a\mathbb Z\), lift its coefficients and raise to \(\varphi(p^a)\). If the original value is zero, the lift is divisible by \(p\) and this power is zero modulo \(p^a\), since \(\varphi(p^a)\ge a\). If the value is one, the lift is a unit and Euler's theorem gives one.

Multilinearize on the Boolean domain. The result has degree at most \(D=(p^b-1)\varphi(p^a)\), hence at most \((n+1)^D\) monomials. Multiply each by the coprime indicator. This product depends on at most \(D\) raw bits and the residue of the old affine form modulo \(c\). The span formula gives an expression by a bounded number of MOD\(_c\) tests of affine forms in these observations, which are themselves affine forms in the raw bits. If \(c=1\), use any fixed auxiliary coprime modulus at least two to express the raw monomial in the same manner. If several coprime moduli are used, a fixed common multiple coprime to \(p\) permits every test. The Boolean lift and the decomposition preserve the entire weighted sum modulo \(p^a\).

Finally multiply the weights of each component by its Chinese remainder idempotent when placing all the new gates in the common sum modulo \(m\). This proves the claimed normal form. For \(m=d=6\), the two degree bounds are one and two because the output components use the fields \(\mathbb F_2\) and \(\mathbb F_3\).

## Equivalence with an isolated common point at modulus six

On \(\{0,1\}^n\) let \(A\) be a sum of \(s_2\) ternary characters \(\omega^{u\cdot x}\) over \(\mathbb F_4\), and \(B\) a sum of \(s_3\) binary characters \((-1)^{v\cdot x}\) over \(\mathbb F_3\). Let both be nonzero at zero and require that for each nonzero input at least one of them vanish. Then \(A^3\) and \(B^2\) are Boolean-valued in the binary and ternary fields. Expansion gives at most \(s_2^3\) and \(s_3^2\) characters, respectively. A ternary character is an \(\mathbb F_4\)-linear combination of the three residue indicators of its affine form. Apply an \(\mathbb F_2\)-linear map \(\mathbb F_4\to\mathbb F_2\) fixing one. This changes coefficients and preserves the binary Boolean values. The binary characters are linear combinations over \(\mathbb F_3\) of parity indicators. One generalized MOD₆ gate can now test the joint residue \((1,1)\). Thus an isolated common point gives a generalized depth-two MOD₆ circuit for the point indicator with \(O(s_2^3+s_3^2)\) bottom gates.

Conversely, take an arbitrary such depth-two circuit for the point indicator. At zero retain the preactivation residue in each component. At a nonzero point the pair of residues differs from the retained pair, since the top rejects. After the coprime-channel normalization, testing equality with each component of the retained pair gives sparse character sums of the two kinds above. The complexity overhead is polynomial in \(n\) and the bottom gate count. This proves the equivalence, up to a polynomial change in size, between an isolated common-support bound for such sparse sums and the full superpolynomial generalized depth-two MOD₆ lower bound for the point indicator.

The affine digit-polynomial argument is the same ingredient used in the [mixed-modulus cut lower bound](mixed-modulus-cut-lower.md#covers-over-different-fields). The normal form adds a prime-power exact lift and a coprime span calculation. It preserves depth and all residues. It gives a reduction of the lower-bound problem to an isolated common-support question, rather than a lower bound for unrestricted sparse sums.
