# Exponential bounds for signed modular circuits computing inner product

Let \(z=(x,y)\in\{0,1\}^{2n}\) and \(F(z)=(-1)^{\sum_{i=1}^n x_i y_i}\). Fix a finite abelian group \(G\). A term is the conjunction of any number of tests

\[
  \sum_{i=1}^{2n} g_i z_i\in A,
  \qquad g_i\in G,\quad A\subseteq G.
\]

An affine offset can be absorbed into \(A\). There is a constant \(c_G>0\) such that for every term \(T\) and all sufficiently large \(n\),

\[
  \big|\mathbb E[F(z)T(z)]\big|\le 2^{-c_G n}.
\tag{1}
\]

The expectation is under the uniform Boolean cube. The estimate is independent of the number of tests per term. It includes positive and negated fixed-modulus tests. It also includes each AND term in an \(\mathrm{AND}\circ\mathrm{ANY}_{d}\circ\mathrm{MOD}_m\) circuit for fixed \(d,m\), by taking \(G=(\mathbb Z_m)^d\) and absorbing the \(d\)-input Boolean function into the accepting set \(A\).

Consequently a signed DNF computing either fiber of inner product needs \(2^{\Omega_G(n)}\) terms. A term in such a DNF is supported on the target fiber, so its density equals the absolute correlation in (1). Each target fiber has density \((1\pm2^{-n})/2\), and the union bound gives the claim. More generally suppose a score \(S=\sum_{j=1}^t w_jT_j-\theta\) has \(F(z) S(z)\ge\Delta>0\) for all inputs. The constant-one function is an empty term. Taking expectations and applying (1) gives

\[
  \Delta\le\mathbb E[FS]\le (|\theta|+\textstyle\sum_j |w_j|)2^{-c_G n}.
\]

Thus a polynomial-margin normalization cannot use polynomially many polynomially bounded weights. Unweighted majority requires exponential top fan-in. The same argument applies to the other polarity of the target.

For \(\mathrm{MOD}_6\) the top fan-in is \(2^{\Theta(n)}\). For the upper bound, take one term for each \(a\in\{0,1\}^n\). The term imposes \(x=a\) through \(n\) single-input equality tests and imposes \(3\sum_i a_i y_i\equiv 3b\pmod 6\) for the target output \(b\in\{0,1\}\). The OR of these \(2^n\) terms computes the target with \(2^{O(n)}\) gates and wires.

## Singleton systems and bounded local constraints

A singleton system is a conjunction of tests \(\sum_i g_i z_i=a\). Its indicator \(1_E\) has the form \(1_{u(x)=v(y)}\), where the two labels are the vectors of local partial sums, with the constants assigned to either side. Let \(X_a,Y_a\) be the fibers of the common label \(a\). The \(2^n\times2^n\) matrix \(W_{xy}=F(x,y)\) satisfies \(WW^{\mathsf T}=2^n I\), so

\[
  \big|\mathbb E[F1_{X_a\times Y_a}]\big|
  \le 2^{-n/2}\sqrt{\Pr[x\in X_a]\Pr[y\in Y_a]}.
\]

Sum over \(a\) and apply Cauchy–Schwarz to get \(\big|\mathbb E[F1_E]\big|\le 2^{-n/2}\). Input literals can be included in the singleton system by taking a one-coordinate equation with any nonzero coefficient. For the trivial group, include them as restrictions on the local labels. The uniform singleton estimate is formalized by the Lean theorem `ip_abs_average_comparison_intersection_le`. [ComparisonDiscrepancy.lean](ComparisonDiscrepancy.lean)

We next allow a conjunction \(C\) of Boolean predicates depending on at most \(k\) raw bits each, for a fixed \(k\). We show \(\big|\mathbb E[F1_E C]\big|\le \exp(-\Omega_k(n))\) by induction on \(k\). The case \(k=0\) follows from the singleton estimate. Drop identically true predicates and handle an identically false predicate by zero. Choose a maximal family of predicates with pairwise disjoint nonempty supports. If it has at least \(r\) members, those predicates are independent under the uniform cube and each rejects at least a \(2^{-k}\) fraction. The conjunction then has density at most \(\exp(-r2^{-k})\). Otherwise fix \(U\), the union of their supports. It has size at most \(k(r-1)\). By maximality every predicate touches \(U\). For each assignment to \(U\), rewrite each predicate on its remaining support of size at most \(k-1\), and add the assignment to \(E\) as singleton constraints. This gives a disjoint partition into at most \(2^{kr}\) systems with local width \(k-1\), all on the original uniform cube. Taking \(r=\lfloor\eta_k(2n)\rfloor\) for a sufficiently small fixed \(\eta_k>0\) gives an exponential bound in both cases. The choice of \(\eta_k\) uses only the induction exponent at \(k-1\).

## Structural simplification and induction

We use the target-independent simplification lemma of Chattopadhyay and Lovett, *Linear Systems over Finite Abelian Groups*, CCC 2011, Lemma 17 in the authors' full version. The cyclic version is Lemma 9. For a fixed group \(H\), their class \(L_N(H,k)\) consists of systems of \(H\)-linear tests on \(N\) raw Boolean variables. In each test the accepting set may depend on at most \(k\) raw variables, and trivial tests can be removed. For every \(1\le r\le N\), such a system satisfies one of the two alternatives below, with \(c\) depending only on \(H,k\).

- Its density is at most \(\exp(-r/c)\).
- It is a disjoint union of at most \(\exp(cr)\) systems. Each new system is the conjunction of singleton equations, \(H\)-tests whose local dependence has decreased from \(k\) to \(k-1\) (absent if \(k=0\)), and tests over proper subgroups of \(H\). For those tests the bound on local dependence is \(k+|H|^2\), independent of \(r\).

Disjointness follows from the construction of the pieces by fixing common raw bits and common linear-form values, and is used explicitly in their proof of Theorem 7 for the cyclic version. At every step the same \(N\)-variable uniform measure is used. [Chattopadhyay–Lovett, full version](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf)

Fix \(G\) and permit a conjunction of a singleton system over \(G\) and systems in \(L_N(H,\kappa(H))\) for subgroups \(H\le G\), with \(-1\) indicating absence. A singleton equation over a subgroup is also an equation over \(G\). Order the subgroups by decreasing cardinality with a fixed tie order, and induct lexicographically on their finitely many local-dependence bounds. The base cases with no nontrivial subgroup are handled by the bounded-local-constraint argument, with \(k=\max(\kappa(\{0\}),0)\).

For the induction step take the first nontrivial subgroup \(H\) present and apply the simplification lemma to its subsystem. In the density alternative the full conjunction inherits the density bound. In the partition alternative intersect each of its disjoint pieces with all the other systems. The profile decreases lexicographically because the \(H\) bound drops and the new proper subgroups occur later. Merge singleton restrictions into the ambient singleton system. The child profile can be bounded by one fixed lower profile determined by the parent profile, independently of \(r\). If the induction exponent for that profile is \(b>0\), then the total correlation is at most \(\exp(cr)\exp(-bN)\) by the triangle inequality. Take \(r=\lfloor\eta N\rfloor\) with \(0<\eta<b/(2c)\) and \(\eta\le1/2\). Both alternatives give \(\exp(-\Omega(N))\). This proves (1) by starting with the \(G\)-subsystem of local-dependence bound zero.

The same proof applies to any family of targets with exponentially small rectangle discrepancy under the uniform product measure. If every rectangle has absolute signed mass at most \(\delta\), the singleton class bound is at most \(\sqrt\delta\). For the disjoint label rectangles \(X_a\times Y_a\), bound their individual masses by \(\min(\delta,p_aq_a)\le\sqrt\delta\sqrt{p_aq_a}\) and sum.

## Application to the pinned inner-product verifier

The width-three pinned verifier has a unique extension for every pin input \((x,y)\). Its last witness bit is \(r_n=\mathrm{IP}_n(x,y)\). The positive cycle-triple flag of the sparse cover equals \(r_n\). In the ordered cut, place \(r_n\) first among the \(p\) free bits and fix the second-scan address at position \(2^{p-1}\), state \(1\). Every coherent cut reads \(r_n\) there. In either representation the selected output is therefore an inner-product test. Fixing any auxiliary query inputs in a modular linear test only translates its accepting set. A circuit in the fixed-group model for the flag or cut query inherits the exponential top-fan-in lower bound. [Verifier and fixed-output reductions](coset-depth-three.md)

## Scope and closest results

Chattopadhyay–Wigderson proved exponential lower bounds for generalized fixed squarefree modular tests with at most two prime factors against coprime modular targets. Chattopadhyay–Lovett extended those bounds to fixed finite abelian groups. Their scalar modular targets require coprimality. Here the target takes its signs from binary inner product, and the singleton estimate comes from the Hadamard norm. The simplification lemma is the same. [Chattopadhyay–Wigderson, Theorem 1](https://www.math.ias.edu/files/Chatt_Linear.pdf) · [Chattopadhyay–Lovett, Lemmas 9 and 17](https://www.tcs.tifr.res.in/~arkadev/linear_composite_1-4-11_full.pdf)

Grolmusz's exponential lower bound for binary inner product permits arbitrary local equality predicates at the bottom when each AND uses their positive outputs. His communication protocol tests whether two full label vectors coincide. Signed outputs require the extra analysis above for modular linear tests. Beigel–Maciel also permits negation of a whole AND, and their reductions for ANDs of modular gates use positive inputs from those gates. [Grolmusz, Theorem 4 and Lemma 8](https://grolmusz.pitgroup.org/wordpress/wp-content/uploads/trade.pdf) · [Beigel–Maciel, §2 and Theorem 8](https://eccc.weizmann.ac.il/report/1997/002/)

The signed syntax is the one expanded in Appendix A of Riazanov–Sofronova–Sokolov. Their Problem 22 considers ANDs of separate arbitrary CNFs over transformed inputs. The present argument handles the signed DNF over fixed modular tests directly. [Riazanov–Sofronova–Sokolov, §4 and Appendix A](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.112/LIPIcs.ITCS.2026.112.html)

There is a subexponential upper bound for signed DNF with arbitrary local equality predicates even with three labels per predicate. Partition the \(n\) pairs of raw bits into blocks of size at most \(b=\lceil\sqrt n\rceil\). For fixed block assignments \(x_B=a,y_B=b'\), one three-label equality accepts exactly that event because the two sides use a shared label on their specified assignment and distinct private labels elsewhere. For each block output value, an AND of negated such equalities excludes all block assignments of the other parity. An OR over the block parity patterns with the required global parity gives a signed DNF of size and wire count \(2^{O(\sqrt n)}\).
