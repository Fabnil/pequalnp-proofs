# Lower bounds for signed comparison gates and modular tests

Exact binary inner product on \(2n\) inputs requires
\(\Omega(n^3/\log^3(n+1))\) gates in a DNF of signed comparisons, counting the term gates and the distinct comparison gates. A comparison gate tests \(a(x)=b(y)\), where \(a,b\) are arbitrary local maps of the two input halves to the same finite label set. Either polarity can occur in any number of terms. Gate sharing, unbounded term width and unrestricted local computation inside the maps are allowed. A signed modular test of any modulus is a special case, including disequality at the output of a \(\mathrm{MOD}_6\) gate. The proof also allows a threshold output of inverse-polynomial normalized margin.

For congruence tests of one fixed modulus this argument improves the bound to \(\Omega(n^3/\log^2(n+1))\). A separate structural argument gives an exponential bound for that case. The comparison theorem here also applies to arbitrary local maps and to mixtures of moduli without a fixed common multiple. [Fixed-group exponential estimate](fixed-modulus-exponential.md)

## A finite intersection principle

Take a probability space with a real function \(h\) bounded by one in absolute value and a family of events \(\mathcal A\). Include the full space and the empty event, and assume \(\mathcal A\) is closed under finite intersections. Suppose
\[
 |\mathbb E[h\,1_A]|\le 2^{-D}\qquad(A\in\mathcal A). \tag{1}
\]
Use a pool \(F_1,\ldots,F_s\in\mathcal A\) of events that may be negated. Each term is an indicator
\[
 G_j=1_{P_j}\prod_{i\in N_j}(1-1_{F_i}),\qquad P_j\in\mathcal A,
\]
with unrestricted positive mask \(P_j\) and a set of distinct indices \(N_j\). Let \(\sum_j|w_j|+|\beta|\le1\). Suppose
\[
 h\left(\sum_jw_jG_j-\beta\right)\ge\gamma>0
 \quad\text{pointwise}. \tag{2}
\]
For \(D\ge C\log_2(16/\gamma)\) with an absolute sufficiently large \(C\), this requires
\[
 s=\Omega\!\left(
     \frac{D^3}{\log_2(16s/\gamma)\,\log_2^2(16/\gamma)}\right).
 \tag{3}
\]
The case \(s=0\) contradicts (1) and (2) directly. A top OR with \(t\) terms has such a representation with \(w_j=2/(2t+1)\), \(\beta=1/(2t+1)\) and \(\gamma=1/(2t+1)\), upon orienting \(h=+1\) to its accepted label. A weighted threshold with integer weights and a polynomial bound on the sum of their absolute values has inverse-polynomial normalized margin by putting its threshold between consecutive integers. Equation (3) counts shared negated identities even if the number or weight of the terms is given separately.

## Correlation demands many cheap tests after restriction

On a current event \(C_0\in\mathcal A\) of positive measure, write \(u=\log_2(1/\Pr[C_0])\) and use conditional expectation. By (1), for every intersection used below,
\[
 \left|\mathbb E_{C_0}[h\,1_A]\right|\le 2^{-D+u}.
 \tag{4}
\]
Call a test cheap on \(C_0\) when
\(\gamma/(16s)\le\Pr_{C_0}[F_i]<1\). Terms identically zero on \(C_0\) are dead. An event of conditional probability one kills terms using its negation and events of conditional probability zero can be ignored. In a live term, temporarily drop the remaining negated tests whose failure probability is below \(\gamma/(16s)\). This changes signed correlation by at most \(\gamma/16\).

If a simplified term uses \(b\ge1\) cheap tests, let \(K\) count their failures. Every moment of \(K/b\) multiplied by \(h1_{P_j}\) is an average over intersections of these failures and the positive mask. Thus its absolute conditional mean is at most \(2^{-D+u}\), including the constant moment. Approximate \([K=0]\) on \(0,\ldots,b\) to error \(\varepsilon=\gamma/16\) by a polynomial of degree \(d=O(\min(b,\sqrt{b\log(1/\varepsilon)}))\) in \(K/b\). Its monomial coefficient sum is at most \(\exp(O(d))\). For the latter bound, interpolate the values on the integer grid at \(d+1\) approximately equally spaced grid points after dividing by \(b\). The Lagrange denominators are at least \((2d)^{-d}j!(d-j)!\) in magnitude and the numerators have coefficient sum at most \(2^d\). Summing bounds the coefficient sum by \(2(8e)^d\). [Small-error NOR approximation, de Wolf](https://arxiv.org/abs/0802.1816) · [Normalized moment transfer](AffineCellMoments.lean)

For \(u\le D/4\), a sufficiently small absolute \(c\) gives
\[
 L=\left\lfloor cD^2/\log_2(16/\gamma)\right\rfloor
\]
such that any live term with fewer than \(L\) cheap tests has correlation of magnitude at most \(\gamma/4\). This follows by adding the rare-test error, the polynomial approximation error, and \(2^{-D+u}\exp(O(d))\). For \(b=0\), use (4) for the positive mask alone. By (2) and the bound (4) on the conditional mean of \(h\), the total absolute weight of live terms using at least \(L\) cheap tests is at least \(\gamma/2\). Indeed the weighted correlation sum is at least \(3\gamma/4\), and terms with fewer cheap tests contribute no more than \(\gamma/4\) to it.

## Adaptive selection without persistence of cheapness

Put \(p=\ln(16/\gamma)/L\), so \(0<p<1\) under the stated hypothesis after increasing \(C\). Start with the full event and no marked tests. At each step choose any unmarked cheap test \(i\) on the current event, then mark \(i\). Either retain the event or restrict it to \(C_0\cap F_i\). The restriction kills all terms using \(i\) negatively, and its conditional mass is at least \(\gamma/(16s)\). Each identity is processed at most once. Stop when no unmarked cheap test is left. The conditional probabilities of other tests may move in either direction.

Write \(a_j=|N_j\cap\text{marked}|\), \(H\) for the number of restrictions taken, and \(m\) for the number marked. Use the potential
\[
 \Phi=\sum_{\text{live }j}|w_j|(1-p)^{-a_j}
      +\frac{H+p(s-m)}{ps}.
\]
It starts at most two. Give the restriction choice weight \(p\), and give the unchanged-event choice weight \(1-p\). For an affected live term the first choice removes its contribution and the second multiplies it by \(1/(1-p)\), preserving its weighted average. Other terms can only disappear, and the budget term has unchanged weighted average. One of the two choices therefore preserves the upper bound on \(\Phi\). Lean checks this choice through termination with arbitrary changes in eligibility. [Adaptive selection](AdaptiveClauseSelection.lean)

At termination \(H\le2ps\), so the final \(u\) is at most \(2ps\log_2(16s/\gamma)\). Every final cheap test has been marked. Thus the live terms with at least \(L\) cheap tests have total absolute weight at most \(2(1-p)^L\le \gamma/8\). If \(u\le D/4\), this contradicts their required weight of at least \(\gamma/2\). Rearranging the strict inequality on \(u\) yields (3).

The margin argument also gives a small-error version. If (2) holds outside an exceptional set of measure at most \(\gamma 2^{-D/4}/16\), then on \(u\le D/4\) its left side has expectation at least \(7\gamma/8\). This uses the bound \(\big|\sum_j w_jG_j-\beta\big|\le1\) everywhere. The demand for total absolute weight at least \(\gamma/2\) follows with the same constants by taking \(C\) large enough that \(|\mathbb E_{C_0}h|\le\gamma/8\).

## From binary inner product to signed modular gates

Work on independent uniform \(x,y\in\mathbb F_2^n\), and \(h=(-1)^{x\cdot y}\) or its negative. For any rectangle \(U\times V\), Hadamard orthogonality and Cauchy–Schwarz give
\[
\big|\mathbb E[h\,1_{U\times V}]\big|
 \le 2^{-n/2}\sqrt{\Pr[x\in U]\Pr[y\in V]} .
\]
A comparison set is a disjoint union of the rectangles \(a^{-1}(\ell)\times b^{-1}(\ell)\). Summing this bound over labels \(\ell\), the sum of the square roots of the fiber masses is at most one by Cauchy–Schwarz. An intersection of comparisons is itself comparison of tuples. This proves (1) with \(D=n/2\), with no dependence on the number of labels. Lean verifies the rectangle-to-comparison bound and its application to a conjunction of finite heterogeneous comparisons. [Comparison discrepancy](ComparisonDiscrepancy.lean)

A congruence \(\sum_i a_i x_i+\sum_i b_i y_i\equiv c\pmod m\) compares the left partial sum with \(c\) minus the right partial sum. Different gates can have different moduli. A bottom gate testing membership of such a residue in a subset of a fixed modulus is an intersection of disequalities to the forbidden residues. Either polarity of that gate can be written that way with at most \(m\) signed comparisons. This preserves the lower bound for constant moduli even with arbitrary accepting residue sets.

For exact top OR, if total gate count \(S\ge n^3\) the stated lower bound already holds. Otherwise \(s,t\le S\), and (3) gives \(s=\Omega(n^3/\log^3(n+1))\). The same bound on distinct negated identities holds for a threshold with normalized margin \(\gamma\ge n^{-C_1}\) for fixed \(C_1\). A high-width clause consisting of disequality literals is also admitted at unit comparison cost: its failure set is an intersection of equalities, hence one tuple comparison. This subsumes the affine clauses used for the earlier bottom-XOR bound. [Affine clauses at depth four](affine-depth-four-lower-bound.md)

The width-three pinned inner-product verifier has one extension for each pin input. A fixed flag of the sparse cover reads its last witness bit. A fixed address of the ordered cut reads the same bit. Restricting those output ports preserves signed modular tests, since fixed inputs only change residue constants. For local comparisons it preserves the model when the data are split into the two original halves and auxiliary address inputs are fixed. The lower bound applies to either representation in these models. [Verifier and fixed-output reductions](coset-depth-three.md)

## A second explicit target for a fixed composite modulus

On \(N\) independent uniform bits set \(f(z)=[\sum_i z_i\equiv0\pmod q]\) and \(h=f-1/q\), where \(q,m\ge2\) are fixed and coprime. Let \(\mathcal A\) be intersections of positive modular congruences modulo \(m\) with arbitrary coefficients. A congruence indicator has a character expansion with sum of absolute coefficients one. Products of congruence indicators retain this bound over the mod-\(m\) characters \(\chi_b(z)=\exp(2\pi i\sum_i b_i z_i/m)\). For each of these,
\[
\mathbb E[h\chi_b]
 = \frac1q\sum_{a=1}^{q-1}\prod_{i=1}^N
     \frac{1+\exp(2\pi i(a/q+b_i/m))}{2}.
\]
Coprimality makes every angle \(a/q+b_i/m\) have distance at least \(1/(qm)\) from the integers. Thus (1) holds with \(2^{-D}=\cos(\pi/(qm))^N\). Also \(h\) has the sign of \(2f-1\) and magnitude at least \(1/q\), so an exact circuit of normalized sign margin \(\gamma\) has margin at least \(\gamma/q\) in (2). This is the linear uniformity bound used by Chattopadhyay, Goyal, Pudlák and Thérien. The next step combines it with a bound on the size of a consistent Boolean fiber. [Linear uniformity, §2.1](https://www.cs.mcgill.ca/~navin/Papers/main12.pdf)

## A sharper count for fixed-modulus tests

The same authors give a consequence of Olson's zero-sum bound and a Davenport constant estimate. On an \(N\)-bit cube, any nonempty system of \(H\) congruences modulo a fixed \(m\) has probability at least \(2^{-K_m H}\) for a constant \(K_m\). This is an absolute density bound on the system as a whole. Individual conditional probabilities can be small. Congruences modulo divisors of \(m\) lift to modulus \(m\) by multiplying the equation by the corresponding factor. [Chattopadhyay et al., Corollary 9 and Theorem 10](https://www.cs.mcgill.ca/~navin/Papers/main12.pdf)

In the selection proof, make every negative test of conditional probability strictly between zero and one eligible. A selected restriction remains nonempty and adds one congruence. There are no discarded tests in the local polynomial estimate. All other steps apply with the same \(L\), \(p\), marked identities and potential. At exhaustion the density bound directly gives \(u\le K_m H\le 2K_m ps\), even if an individual selected test was conditionally rare. Contradiction for \(u\le D/4\) now gives
\[
 s=\Omega_m\!\left(D^3/\log_2^2(16/\gamma)\right).
\]
For the two targets above \(D\) is linear in the number of input bits. The margin of an OR of \(t\) terms has inverse polynomial size whenever the circuit size is polynomial. Thus exact signed \(\mathrm{DNF}\circ\mathrm{MOD}_6\) for either inner product or \(\mathrm{MOD}_5\) requires \(\Omega(n^3/\log^2(n+1))\) total gates. For the additional OR layer of total width at most \(w\), each selected head can choose any nonempty refinement of the failure and adds at most \(w\) congruences. For fixed \(w\) the same log improvement holds, using the local moment estimate with \(b\le w\).

For \(\mathrm{MOD}_5\) the stronger exponential bound was already proved by Chattopadhyay and Wigderson. For inner product the companion proof obtains an exponential lower bound from the published structural reduction with a different base case. The weighted selection bound here addresses arbitrary comparison maps and also gives explicit margin and modulus tradeoffs. [Chattopadhyay and Wigderson, Theorem 1](https://www.math.ias.edu/files/Chatt_Linear.pdf) · [Companion proof](fixed-modulus-exponential.md)

## An additional OR layer with bounded equality occurrences

Replace each negated test by a clause that is an OR of signed comparisons, with at most \(b\) equality literals and arbitrary many disequality literals. Count \(s\) distinct such clauses. The failure event is a positive comparison intersection times at most \(b\) complements of comparisons. An intersection of \(j\) failures expands as a signed sum of at most \(2^{bj}\) positive comparison events. For the conditional polynomial estimate on \(K/s'\), where \(s'\) is the cheap clause count of a term, the degree-\(j\) moment bound is therefore \(2^{bj-D+u}\). This replaces \(\exp(O(d))\) by \(\exp(O((b+1)d))\) in the proof. Hence the local demand becomes \(L=\Omega(D^2/[(b+1)^2\log(16/\gamma)])\), when \(D\) is large compared with \((b+1)\log(16/\gamma)\).

To force a cheap clause failure, keep its required equalities and select one subevent certifying every disequality in the failure. For modular tests with moduli at most \(m\), each disequality is a union of at most \(m-1\) alternative residue equalities. A conjunction of such choices captures at least \((m-1)^{-b}\) of the clause failure's conditional mass. For arbitrary comparisons on \(n\) bits per side, at most \(2^{n+1}\) labels appear. Encode them by \(n+1\) bits. A disequality is a union of at most \(2(n+1)\) rectangles certifying a bit mismatch. Each rectangle is an intersection of two local equalities against constants. A choice of one such rectangle for each required mismatch captures at least \((2(n+1))^{-b}\) of the clause failure's conditional mass. Disjointness is unnecessary for this largest-piece argument.

The new restriction is still a positive comparison intersection and kills every term that uses the clause. The proof of (3) applies with \(R=\log_2(16s/\gamma)+b\log_2(m-1)\) in the modular setting or \(R=\log_2(16s/\gamma)+b\log_2(2(n+1))\) for arbitrary comparisons. It gives
\[
 s=\Omega\!\left(\frac{D^3}{(b+1)^2R\,\log_2^2(16/\gamma)}\right).
\]
In particular for fixed \(b\) this gives the same near-cubic lower bound for exact OR–AND–OR above modular or arbitrary comparison literals. The restriction is on the equality polarity in the lowest OR, regardless of the total width.

## Comparison to the known positive case and an upper bound

Grolmusz's exponential lower bound for intersections of modular tests uses gates outputting one on equality to the designated residue. Its communication argument hashes the vector of local residues. It already handles arbitrary positive local comparisons. That result allows negating raw input bits. The present theorem allows the output of each modular test to occur with either sign in an AND term. Those signs appear explicitly in Riazanov, Sofronova and Sokolov's discussion of \(\mathrm{DNF}\circ\mathrm{MOD}_6\). Hansen discusses how the two output conventions differ. [Grolmusz, Theorems 1 and 4 and Lemma 8](https://doi.org/10.1145/195058.195108) · [Hansen, Introduction](https://www.cs.au.dk/~arnsfelt/Papers/depthreduction.pdf) · [RSS, Problem 22 and Appendix A](https://doi.org/10.4230/LIPIcs.ITCS.2026.112)

For arbitrary local comparisons an \(\exp(O(\sqrt n))\) signed upper bound is immediate by blocks. Partition the coordinate pairs into blocks of \(k\) pairs. On a block, enforce its desired label by excluding all rectangles with \(x_{\rm block}=a\) and \(a\cdot y_{\rm block}\) equal to the wrong bit, for \(a\in\mathbb F_2^k\). A rectangle is one three-label comparison: use label zero for membership on each side, and different labels for nonmembership on the two sides. A term uses the comparisons' negations to enforce a profile of block labels. Take the OR over profiles of the required total parity and share the block tests. The count is \(O(\lceil n/k\rceil\, 2^k+2^{\lceil n/k\rceil})\), minimized at \(k\) of order \(\sqrt n\). This upper bound uses arbitrary local computations inside the comparisons. The full range between the polynomial lower and stretched-exponential upper remains open for this model.
