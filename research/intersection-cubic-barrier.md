# A cubic barrier for closed-intersection discrepancy

For every integer \(m\ge1\), there is a finite probability space, a balanced sign \(h\in\{-1,1\}\), and \(s=8m^3\) events \(F_i\) with the following properties.

- The family \(\mathcal A\) consisting of all intersections of the \(F_i\), together with the empty event, contains the full space and is closed under finite intersections.
- Every \(A\in\mathcal A\) satisfies \(\lvert\mathbb E[h1_A]\rvert\le 2^{-m}\). The intersection of fewer than \(m\) events has exactly zero signed mass.
- The sign \(h\) is computed by the OR of \(m\) terms, each a conjunction of \(8m^2\) negated events. Every event occurs in one term. With weights \(2/(2m+1)\) and threshold \(1/(2m+1)\), the normalized pointwise margin is \(1/(2m+1)\).

Thus the closed-intersection hypothesis at discrepancy \(2^{-D}\) and inverse-polynomial normalized margin is compatible with \(O(D^3)\) gates. An improvement beyond cubic in this setting must use additional structure.

## Finite construction

Take independent uniform bits \(U_1,\ldots,U_{2m}\) and write \(T=\sum_i U_i\). For each \(j\in\{1,\ldots,m\}\), let \(Z_j\) be a random subset of \(B=8m^2\) positions of size

\[
k_j(T)=(T-(2j-1))^2.
\]

Conditional on \(T\), take these subsets uniformly and independently. Every \(k_j(T)\) is at most \((2m-1)^2<B/2\). Write \(F_{j,b}=[b\in Z_j]\) and \(h=(-1)^{T+1}\). Because \(0\le T\le 2m\), some \(k_j(T)\) vanishes exactly when \(T\) is odd. Thus \((h+1)/2=\bigvee_j[Z_j=\varnothing]\). The parity of the independent uniform bits is balanced.

Let \(S\) be a set of tested positions, with \(r_j\) positions from block \(j\) and \(r=|S|\). Conditional on \(T=t\), the probability that all tests in \(S\) hold is

\[
P_S(t)=\prod_{j=1}^{m}\frac{(k_j(t))_{r_j}}{(B)_{r_j}},
\qquad (u)_a=\prod_{i=0}^{a-1}(u-i).
\]

When \(r_j>k_j(t)\), the factor vanishes because its numerator contains zero. The displayed expression is a polynomial in \(t\) of degree at most \(2r\). If \(r<m\), every monomial in \(P_S(\sum_i U_i)\) depends on fewer than \(2m\) of the \(U_i\). Averaging over one absent uniform bit kills its product with \((-1)^{T+1}\). This proves \(\mathbb E[h1_{\cap_{i\in S}F_i}]=0\). If \(r\ge m\), each nonzero falling-factorial ratio is at most \((k_j(t)/B)^{r_j}\le2^{-r_j}\). Hence \(\Pr[\cap_{i\in S}F_i]\le2^{-r}\le2^{-m}\), which also bounds its absolute signed mass. The empty event has signed mass zero. The margin follows because on accepted points at least one term is one and on rejected points all terms are zero.

The squared block-size path and the alternating binomial cancellation are the explicit Minsky–Papert distribution of O'Donnell–Servedio and Sherstov. The larger blocks retain the cancellation and make every high-order positive intersection rare. [Sherstov, *Separating AC⁰ from Depth-2 Majority Circuits*, Proposition 4.2 and Theorem 4.3](https://web.cs.ucla.edu/~sherstov/pdf/ac0majmaj.pdf#page=9) · [Klivans–Servedio, *Learning DNF in Time \(2^{\widetilde O(n^{1/3})}\)*, Minsky–Papert proof](https://www.cs.columbia.edu/~rocco/Public/r-main.pdf#page=36)

## Which comparisons this example constrains

The underlying space need not be uniform. Even arbitrary local comparisons can realize the event law approximately under independent binary inputs by storing a sample on one side. With \(M\) possible event vectors, round their probabilities to multiples of \(2^{-L}\) with total variation at most \(M2^{-L}\). Since \(M\le2^{8m^3}\), \(L=8m^3+m+2\) suffices for error at most \(2^{-m-2}\). Use one local sampler on the left, take a constant label on the right, and test each sampled bit by an equality to that label. The DNF identity still holds pointwise on the sampled support. The signed discrepancy changes by at most twice the total variation. In this realization, conditioning on the left sign gives a rectangle of measure near one half with no sign cancellation.

For \(m\ge3\) the law cannot come from affine binary comparisons on uniformly sampled affine inputs, even with vector labels. Each comparison event is an affine system, so its nonzero probability on an affine space is an inverse power of two. The construction instead gives \(\Pr[F_{j,b}]=(m+2(m-(2j-1))^2)/(16m^2)\). For odd \(m\), a central block gives \(1/(16m)\). For even \(m\), a central block gives \((m+2)/(16m^2)\). If \(m\) has an odd prime divisor, that prime remains in the reduced denominator. If \(m\) is a power of two with \(m\ge4\), the reduced numerator is the odd number \(1+m/2>1\). In every case the selected marginal is not an inverse power of two. Conditioning on affine singleton equalities still leaves a uniform affine space, so the obstruction survives those restrictions.

If a proposed construction makes all the failure bits independent, there is a different obstruction. Let \(Z_1,\ldots,Z_s\) be independent Boolean bits with probabilities \(p_i\), and let \(h\) be a monotone decreasing sign in those bits, as it is for the displayed read-once DNF. The coordinate conditional variance of \(h\), averaged over the other bits, is

\[
4p_i(1-p_i)\Pr[i\text{ is pivotal}]=2|\mathrm{Cov}(h,Z_i)|.
\]

The product variance inequality gives \(\mathrm{Var}(h)\le2\sum_i|\mathrm{Cov}(h,Z_i)|\). In the balanced case some singleton correlation has magnitude at least \(1/(2s)\). In the near-balanced case with \(|\mathbb E h|\le\eta\) and \(|\mathbb E[hZ_i]|\le\eta\), it gives \(1-\eta^2\le4s\eta\). Independence of the two input halves alone does not imply independence of the failure bits.

Finally, a comparison restriction cannot hide all the sign information on one side of a dense inner-product cell. Let \(C\) be an intersection of local comparisons on independent uniform \(x,y\in\{0,1\}^n\). The rectangle bound for \((-1)^{x\cdot y}\) still holds after multiplication by any \(g(x)\in[-1,1]\), by Hadamard orthogonality and Cauchy–Schwarz. The equality-fiber proof then gives

\[
\big|\mathbb E[(-1)^{x\cdot y}g(x)1_C]\big|\le2^{-n/2}.
\]

If the restricted sign equals \(g(x)\in\{-1,1\}\) pointwise on \(C\), the left-hand side is \(\Pr[C]\). The restricted cell must then have probability at most \(2^{-n/2}\). The same holds with the sides interchanged. This rules out realizing the example using the one-sided sampler inside a dense inner-product comparison restriction. It leaves open a realization whose sign depends jointly on both sides and preserves the rectangle bound on every comparison intersection.

## Exact translation to rectangle communication

For an exact signed DNF of comparisons on two \(n\)-bit inputs with \(s\) distinct negative comparison identities, \(p\) distinct positive comparison identities, \(t\) terms, and maximum negative width \(w\), there is an exact OR of conjunctions of complemented rectangles with at most \((2n+1)t\) terms and at most \(2(2n+1)sw+2(n+1)p\) distinct complemented rectangles. Here \(w=0\) needs only one trial. In the other direction one comparison with three labels realizes each rectangle. Thus the two models are polynomially equivalent for exact computation. The rectangle model represents the second level of the two-party communication hierarchy, with cost logarithmic in the number of terms and the greatest term width. Polynomial-size circuits correspond to logarithmic communication at this level. The usual class \(\Sigma_2^{\mathrm{cc}}\) allows polylogarithmic communication. [Limits of Preprocessing, §1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol169-ccc2020/LIPIcs.CCC.2020.17/LIPIcs.CCC.2020.17.pdf) · [Lokam, *Complexity Lower Bounds Using Linear Algebra*, §6.3](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/lokam-book.pdf)

For the forward direction, set \(q=2w\) if \(w>0\). Combine the label sets into one finite set by tagging labels with their comparison identities. In one trial, choose a uniform hash from that set to \([q]\) and use it on both input sides. Equality before hashing still implies equality, so the change can only shrink the accepting set. A fixed accepting pair has a satisfied term in the original DNF, and the chance of a collision in any of its at most \(w\) required disequalities is at most \(w/q=1/2\). Averaging shows that some trial covers at least half of the pairs still uncovered. Starting from at most \(2^{2n}\) pairs, \(2n+1\) trials cover them all. No rejecting pair can become accepted. The finite halving proof and exact signed hash compression are checked in Lean for arbitrary finite domains and arbitrary positive masks. [ComparisonCoverAmplification.lean](ComparisonCoverAmplification.lean)

For each hashed negative comparison, forbid the \(q\) rectangles where both hashes equal the same fixed label. Each positive equality is kept exactly by encoding its at most \(2^{n+1}\) occurring labels with \(n+1\) bits. For each position forbid two rectangles, one for each direction of a bit mismatch. Share these positive rectangles across trials and the hashed rectangles across terms of the same trial. This gives the stated counts. Rectangles translate back by mapping membership on both sides to one shared label and nonmembership to distinct private labels. A superpolynomial lower bound for inner product in either model implies one in the other.

## A full-middle-layer obstruction

Let \(n\) be even and large, and restrict both sides to all \(n/2\)-subsets of \([n]\). Fix \(a\in[\epsilon n,(1/2-\epsilon)n]\) with \(0<\epsilon<1/4\). A term of signed comparisons that accepts every pair with \(|x\cap y|=a\) and only accepts pairs with \(|x\cap y|\equiv a\pmod2\) needs \(\exp(\Omega_\epsilon(n))\) distinct negated comparison identities.

The middle-layer graph is connected on the two copies of the slice. Two row vertices differing by one element swap share a column by choosing \(a\) elements in their common part and \(n/2-a\) outside their union. The row graph of single swaps is connected, and every column has a middle-layer neighbor. A positive comparison accepting all layer edges therefore gives the same label to all vertices of the two slices, and imposes no restriction there.

Every failure event of a negative comparison avoids the entire layer. Each matched-label rectangle in it consequently has product density at most \(\eta=\exp(-\Omega_\epsilon(n))\) by the cross version of the Frankl–Rödl forbidden-intersection theorem. If its left and right densities are \(u_\ell,v_\ell\), sum \(u_\ell v_\ell\le\sqrt\eta\sqrt{u_\ell v_\ell}\) over the disjoint fibers and apply Cauchy–Schwarz. The whole failure event has density at most \(\sqrt\eta\). The opposite parity has density bounded below by a constant on the product of slices: apply the Hadamard rectangle estimate and divide by the two slice probabilities, each of order \(n^{-1/2}\). The union of the failure events covers the opposite parity, so their number is exponential. In particular, exact parity of intersection cannot have a small signed DNF in which each term is separately invariant under simultaneous coordinate permutations. Such a term accepting one middle-layer pair accepts the entire middle layer by transitivity. [Keevash–Long, Theorem 1.7](https://people.maths.ox.ac.uk/keevash/papers/franklrodl-journal.pdf)
