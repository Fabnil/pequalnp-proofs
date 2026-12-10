# Quantifier elimination for a bounded number of quadratic tests

Fix a constant number \(k\) of atomic predicates and a constant number of quantified blocks. Each predicate is either a quadratic equation over \(\mathbb F_2\) or a simultaneous system of affine equations over \(\mathbb F_2\). An affine system can have an arbitrary number of rows. Variable blocks can have arbitrary length. For every Boolean combination of the atomic predicates, deterministic polynomial time suffices to evaluate any fixed alternation of existential and universal quantification over the declared blocks. The algorithm also produces an equivalent Boolean combination of a constant number of the same kinds of atoms in the free variables. Here the constants depend on \(k\) and on the number of eliminated blocks.

## One quantified block

Write \(x\) for the retained variables and \(z\) for one block being eliminated. Let \(C(x,z)\in\{0,1\}\) indicate truth of the current Boolean predicate. Regard \(C\) as a function of its \(k\) atomic truth bits and expand it as its unique real multilinear polynomial in those bits. This can be done from its constant-size truth table. Replace each quadratic equation indicator by \((1+(-1)^{Q(x,z)})/2\). Products of affine system indicators concatenate the rows. Products of quadratic characters add their exponents in \(\mathbb F_2\). Thus
\[
C(x,z)=\sum_j c_j\,\mathbf 1[A_jz+B_jx=d_j]\,(-1)^{Q_j(x,z)}
\]
with a constant number of explicitly known rational coefficients \(c_j\). All denominators are powers of two with bounded exponent.

For one summand, Gaussian elimination computes an affine system \(L_j(x)=0\) equivalent to solvability of the displayed affine equations in \(z\). On this domain the solutions have a representation \(z=z_0(x)+K r\), where \(z_0\) is affine, \(K\) is a fixed matrix of full column rank, and \(r\) ranges over a binary cube. Outside this domain the summand contributes zero. In the exponent after substitution, the second-degree part in \(r\) is constant in \(x\); the first-degree coefficients in \(r\) are affine functions of \(x\); the constant term \(c(x)\) is quadratic.

Let \(M\) be the alternating bilinear form obtained by polarizing that second-degree part in \(r\). Gaussian elimination on \(M\) finds a basis consisting of symplectic pairs and a radical basis. This can be done by repeatedly choosing a pair on which \(M\) is one, projecting other vectors off that pair, and retaining the final radical. In the resulting coordinates the exponent is
\[
c(x)+\sum_{i=1}^{h}\big(a_i b_i+\alpha_i(x)a_i+\beta_i(x)b_i\big)+
\sum_{\ell=1}^{d}\gamma_\ell(x)r_\ell,
\]
where every new coefficient is affine in \(x\). Summing the characters in radical coordinates gives zero unless all \(\gamma_\ell(x)\) vanish, and otherwise gives \(2^d\). Each symplectic pair contributes
\[
\sum_{a,b\in\mathbb F_2}(-1)^{ab+\alpha(x)a+\beta(x)b}=2(-1)^{\alpha(x)\beta(x)}.
\]
Indeed, at fixed \(a\), summing in \(b\) gives zero unless \(a=\beta(x)\). This is the ordinary quadratic Walsh sum. Lean checks the pair sum, the radical-coordinate cancellation, and multiplication of characters. The multi-block elimination is proved in text. [Carlet, quadratic Walsh transforms](https://www.math.univ-paris13.fr/~carlet/book-fcts-Bool-vect-crypt-codes.pdf#page=194) · [Lean](QuadraticCharacterSum.lean) · [Axiom audit](quadratic-character-audit.log)

Therefore
\[
\sum_z C(x,z)=\sum_j c_j\,\mathbf 1[\widetilde L_j(x)=0]\,2^{e_j}(-1)^{T_j(x)}
\]
where each \(\widetilde L_j\) combines the two affine solvability systems, \(e_j\) is a fixed nonnegative integer, and \(T_j\) is quadratic. These descriptions take polynomial space and can be computed in polynomial time.

For an existential block, test whether this sum is positive. For a universal block, test whether it equals \(2^{|z|}\). The sum is entirely determined by the truth bits of the new affine systems and the new quadratic equations \(T_j(x)=0\). Enumerating their constant-size truth table and doing exact integer arithmetic after clearing the common denominator produces the new Boolean combination. The integer bit lengths are polynomial in the input size. Successive elimination proves the fixed-block result, as the number of new atoms can grow at each step but is bounded solely by the original constants and the number of quantifier blocks.

## Implication for witness scanning

Suppose a fixed finite alphabet is encoded at each candidate \(w\) and each challenge \(r\) by a vector of a fixed number of jointly quadratic coordinate polynomials. Suppose a candidate qualifies exactly when every challenge letter belongs to a fixed subset of the alphabet. A uniform polynomial-time reduction to this model and its explicit decoder cannot establish hardness of testing whether any candidate qualifies unless P = NP. The direct formula is \(\exists w\,\forall r\) followed by a Boolean combination of those quadratic coordinates. The theorem still applies to ill-formed candidates excluded by an additional bounded Boolean combination of quadratic equations and affine systems.

For an indexed transition word on a fixed state width with joint degree two, evaluate the decoder at each of the constantly many raw states. A test that the resulting letter belongs to a fixed set is a Boolean combination of a constant number of quadratic equations in the clock bits. The theorem therefore applies to direct candidate-and-challenge schedules using binary clock fields, even with affine address constraints of arbitrary row count. At cubic degree, switching among quadratic gate checks with auxiliary challenge variables implements a hard test of exactly this form, so the quantifier elimination boundary is genuine.

The statement leaves out numeric comparisons between variable-width quantified addresses unless those constraints themselves have the stated description. A comparison can be expanded across the first differing coordinate, which gives polynomially many affine systems, beyond the constant-atom reduction above. Consequently this proof gives a tractable direct scan and does not classify arbitrary products of quadratic indexed ordered letters.
