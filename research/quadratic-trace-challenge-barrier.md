# A barrier for quadratic trace challenges

Let \(x\in\mathbb F_2^n\) be the input, \(a\) the proposed trace and \(r\) the challenge. Suppose a verifier uses \(k\) jointly quadratic Boolean polynomials \(Q_i(x,a,r)\), and accepts \(a\) exactly when all \(k\) polynomials vanish for every challenge. The language \(f(x)=[\exists a\text{ accepted}]\) has constant-error probabilistic degree \(O(k+1)\) over \(\mathbb F_2\), independent of the numbers of trace and challenge bits. Thus even Majority requires \(k=\Omega(\sqrt n)\) in this model. In particular a universal trace checker cannot replace the cubic clock test in the ordered-word compiler by logarithmically many jointly quadratic fresh outputs with this acceptance rule. The obstruction permits nondeterministic traces and applies without assuming uniformity.

## Affine constraints and a quadratic core

Group every monomial by its positive-degree challenge part. A coefficient of a linear challenge monomial is affine in \((x,a)\). A coefficient of a quadratic challenge monomial is constant. The coefficient of the empty monomial is a quadratic polynomial in \((x,a)\). By uniqueness of the multilinear form, vanishing on the full challenge cube imposes an affine system in \((x,a)\) and at most \(k\) quadratic equations.

The same conclusion holds if the allowed challenges are any fixed set, and each challenge \(r\) imposes an arbitrary fixed list of affine tests of the \(k\) outputs. Write \(Q(x,a,r)=q(x,a)+L_r(x,a)\) with \(q\) quadratic and \(L_r\) affine. Each test has the form \(\lambda\cdot q(x,a)=\ell(x,a)\) with \(\ell\) affine. Choose at most \(k\) tests whose row vectors \(\lambda\) span the others. The chosen tests supply the quadratic equations. In each remaining test substitute its linear combination of chosen equations, leaving just an affine equation. This argument allows different challenge sets for the different channels and a fixed challenge-dependent target vector.

Project the affine system on \(x\), giving an affine domain \(D\). On \(D\) the possible traces for that affine system have form \(a_0(x)+Bz\), where \(a_0\) is affine and \(z\) ranges over a fixed binary cube. An affine section on \(D\) extends to one on the full input space. This follows by solving the constant coefficient matrix of the affine trace variables, or by choosing bases of the two linear spaces. Let \(q_i(x,z)\) be the retained equations after substitution. With polynomial operations over \(\mathbb F_2\), put
\[
W_z(x)=\prod_{i=1}^{k'}(1+q_i(x,z)),\qquad k'\le k.
\]
For each fixed \(z\), \(W_z\) has degree at most \(2k\) in \(x\). Therefore
\[
f(x)=[x\in D]\ \land\ \bigvee_z W_z(x).
\]
If the selected output of the trace is an affine bit, requiring that bit to be one can be incorporated into the affine system. An output condition of degree \(j\) instead adds at most \(j\) to the degree of \(W_z\).

## Probabilistic degree and width

The OR of any finite list of bits can be estimated by the OR of \(t\) independent uniformly random parity sums of the list. For the all-zero list, the result is always zero. For every other list, a random parity is balanced and the error is \(2^{-t}\). Applying this to the bits \(W_z(x)\) gives a probabilistic polynomial of degree at most \(2kt\), since each random parity has degree at most \(2k\) and the final OR has degree at most \(t\). This degree argument imposes no bound on the cost of representing the sampled polynomial. The same construction applied to the list of affine violations of \(D\), followed by a complement, gives a membership estimate of degree at most \(t\). Their product has degree at most \(t(2k+1)\) and pointwise error at most \(2^{1-t}\). With \(t=5\) this is at most \(1/16\).

The classical constant-error probabilistic degree lower bound for Majority over \(\mathbb F_2\) is \(\Omega(\sqrt n)\). Thus in the trace model above Majority needs \(\Omega(\sqrt n)\) channels. This applies to a legitimate source succinct word: on two ordered states, choose the elementary upward move at old address \(x\) exactly when \(\operatorname{Maj}(x)=1\); otherwise choose identity. An accepting execution trace for the upward direction exists exactly on the majority inputs. The shared old address is a literal input to the verifier, so its bits cannot be fixed separately for each input. If the channels all occupy physical state coordinates, their required number exceeds the \(O(\log n)\) bit budget for polynomial physical width. [Smolensky's lower bound, stated as Lemma 4.7 by Srinivasan](https://theoretics.episciences.org/10185/pdf)

## Exact evaluation and small circuits

With polynomially many variables and explicit ANF, the full-cube language has a uniform exact algorithm using \(2^k \operatorname{poly}(N)\) operations, where \(N\) includes the representation and variable counts. Reduce the affine system and, for a supplied \(x\), count solutions of the remaining quadratic equations by the character identity
\[
2^{-k'}\sum_{\lambda\in\mathbb F_2^{k'}}\sum_z (-1)^{\lambda\cdot q(x,z)}.
\]
Each inner quadratic sum is computable in polynomial time. If a cross term \(z_i z_j\) is present, write its exponent as \(z_i z_j+Az_i+Bz_j+C\) with \(A,B\) affine in the remaining variables. Summing over the displayed pair gives \(2(-1)^{AB+C}\), reducing the variable count by two and retaining degree at most two. An affine exponent gives zero, or a signed full cube size, by a direct sum. This gives polynomial time for \(k=O(\log N)\).

There is also a nonuniform depth-four circuit of size \(2^{2k}\operatorname{poly}(n,k)\) with parity gates. For fixed \(x\), a nonzero \(W_z(x)\) as a polynomial in \(z\) has support density at least \(2^{-2k}\). To see this, choose a monomial of maximum degree. Fixing any assignment to the other variables preserves its coefficient, so some assignment to its own variables gives value one. A fixed list of \(\lceil(n+1)\ln(2)\,2^{2k}\rceil\) independent witness samples has positive probability of hitting every nonempty fiber, by the union bound over \(2^n\) inputs. Hardwire such a list. For each list entry test the affine domain and its quadratic equations with a layer of pairwise ANDs, a layer of parities, and an AND. OR these answers. Logarithmically many channels give polynomial circuit size.

If an input has a unique accepted trace, the affine free dimension is at most \(2k\). Indeed on a cube of dimension greater than \(2k\), the parity of the witness count is zero because each monomial in \(W_z\) omits a free coordinate and sums to zero. This gives a second small circuit construction for unique traces by direct enumeration of all free coordinates. The width and probabilistic-degree obstruction above does not require uniqueness.

## A nonlinear image-test extension

Suppose the challenge dependence has form \(Q(x,a,r)=q(x,a)+A(x,a)r\), with \(q\) quadratic, every entry of \(A\) affine, and no quadratic part in \(r\). Allow any fixed accepting set \(K\subseteq\mathbb F_2^k\), and require \(Q(x,a,r)\in K\) for every \(r\) in the full cube. Its image is an affine subspace. Enumerate all affine subspaces \(U\subseteq K\). For each, requiring \(q\in U\) gives at most \(k\) quadratic equations and requiring all columns of \(A\) in the direction space of \(U\) gives affine equations. There are at most \(2^{k^2+k}\) affine subspaces, counting a point and \(k\) spanning vectors. Apply the preceding elimination separately to each \(U\).

The resulting language has pointwise probabilistic degree \(O(k^2+1)\). For every branch, estimate its affine domain with \(k^2+k+5\) random parity checks. A union bound shows that for a fixed input all branch domain estimates are correct with probability at least \(31/32\). Multiply each branch's estimated domain by each of its degree-\(2k\) witness indicators. OR all these products with five random parity checks. The product list has degree \(O(k^2+1)\), and the total error is at most \(1/16\). Hence even this nonlinear test of an affine challenge image needs \(k=\Omega(n^{1/4})\) channels for Majority. The argument can also yield exact depth-four parity circuits of size \(2^{O(k^2)}\operatorname{poly}(n,k)\) by sampling separately for each affine subspace and combining the final ORs.

Both statements restrict the verification architecture. They leave open verifiers that use a trajectory to aggregate checks, whose admissible challenges depend on the trace or state, or that exploit quadratic challenge dependence with nonlinear output tests. In particular a fresh cubic row used through a sufficiently simple phase selector still remains a possible route to a degree-four compiler.

[Lean](./QuadraticTraceChallenges.lean) checks the extraction of all coefficients of a quadratic challenge polynomial and the exact balance of a random parity on any nonempty witness set. The affine projection, degree bounds, sample counting and transfers from the literature are established by the written arguments. [Axiom audit](./quadratic-trace-challenges-audit.log)
