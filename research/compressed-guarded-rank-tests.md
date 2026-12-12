# Testing rank promises for compressed ordered clocks

An instruction on the chain \(0,\ldots,N\) is a clipped translation
\[
f(q)=\operatorname{clip}_{[\ell,u]}(q+c),\qquad 0\le\ell\le u\le N.
\]
A depth-\(d\) decision tree selects the three integers at each terminal from the public Boolean inputs. Let \(n\) count the distinct bit names used by these trees. The tester relabels these names consecutively and any reported counterexample takes unused bits to be zero. A straight-line grammar has one instruction at each terminal and concatenations at its other nodes. References to the same node use the same public bits. Its root is one ordered word for every assignment \(x\). The width, grammar, and all integer constants are public. Integer widths and layer indices are binary.

Fix an integer \(0\le H<N\). The question is whether every \(x\) gives full product rank at least \(N+1-H\).

**Theorem.** There is a deterministic
\(2^{O(d(H+1)(d+\log(H+2)))}\operatorname{poly}(L)\)-time test on a grammar of description length \(L\). An invalid promise yields an explicit falsifying \(x\). Uniform random tests give a one-sided \(2^{O(d(H+1))}\operatorname{poly}(L)\)-time algorithm. These bounds are fixed-parameter in \(H,d\) and use the compressed description length.

For explicit lists with one raw read per layer, validation is polynomial. For straight-line grammars it is coNP-complete even with one raw read per layer, no identity letters, only the two saturated unit shifts, and rank at least two on every input. ETH excludes a \(2^{o(H)}\operatorname{poly}(L)\)-time algorithm on this compressed family. The same grammar class admits a uniform polynomial-size backward cut for every safe word, even at inputs below the claimed rank threshold.

## From rank to bounded integer scores

Fix \(x\) and let \(P_i=\sum_{j\le i}c_j\), with \(P_0=0\). Subtracting \(P_i\) from the current state turns step \(i\) into projection onto \(I_i=[\ell_i-P_i,u_i-P_i]\). Include \(I_0=[0,N]\), and write \(L_i,R_i\) for the translated endpoints. The product has rank at least \(N+1-H\) exactly when
\[
L_i+N-H\le R_j\quad\text{for all }i,j.
\]
While the running intersection is nonempty, its endpoints are the images in the translated coordinate. If a next interval is disjoint from it, all current values go to one endpoint, and subsequent projections remain constant. This also covers singleton intersections. The assumption \(H<N\) makes the target rank at least two. [Prior projection identities](clipped-rank-defect-horizon.md)

When the displayed inequalities hold, the two comparisons with \(I_0\) give \(L_i\le H\) and \(R_i\ge N-H\). Each interval has width at most \(N\), so \(L_i\ge-H\) and \(R_i\le N+H\). Consequently the rank condition is **equivalent** to
\[
 F_{ij}(x)=N+L_i(x)-R_j(x)\ \in[-2H,H]\qquad\text{for all }i,j .
\]
Membership in this interval includes the required upper inequality. Its lower endpoint is useful when testing the universal promise. The leaf indicators of a depth-\(d\) raw decision tree are products of at most \(d\) literals. Adding the local integer functions to form \(P_i\), \(L_i\), \(R_i\) and \(F_{ij}\) leaves real multilinear degree at most \(d\). The bounds measure raw reads, including adaptive reads.

## One deterministic test family for all pair scores

For every integer function \(F\) of degree at most \(d\), write \(F\) in the sign basis on \(\{-1,1\}^n\). Its coefficients are multiples of \(2^{-d}\). In the zero-one monomial basis the coefficients are integer finite differences of \(F\). Substituting a half times one plus the sign variable proves the granularity statement. [Fourier degree and granularity for Boolean functions](https://arxiv.org/abs/1801.08564)

List every subset of the read coordinates of each leaf in each decision tree in the grammar, and add the empty subset. The resulting family \(\mathcal S\) has size at most \(1+2^d L\). It contains every sign-monomial support of each local output and hence of all \(F_{ij}\). Repeated occurrences of the same terminal change coefficients, while the set of possible monomial supports stays within \(\mathcal S\).

Choose a binary field of size \(q_0> n|\mathcal S|^2\), within a factor two of this bound. Associate to \(S\in\mathcal S\) the polynomial \(p_S(Z)=\sum_{i\in S}Z^i\), with coordinates numbered \(0,\ldots,n-1\). There is a point \(a\) where these values are all distinct. Each nonzero difference has fewer than \(n\) roots, so an exhaustive scan of the field finds such an \(a\) in \(2^{O(d)}\operatorname{poly}(L)\) time. Fix a nonzero binary linear functional \(\lambda\) on the field. Use signs \(s_i(y)=(-1)^{\lambda(ya^i)}\), one assignment for each field element \(y\). The product of the characters for \(S,T\) then averages to zero if \(S\ne T\), since \(p_S(a)-p_T(a)\ne0\) and multiplying \(y\) by this difference permutes the field. If \(S=T\) this average is one.

First test rank at each of these assignments. If every test passes, take any score \(F_{ij}\). Every evaluated value is in \([-2H,H]\). By orthogonality on this sample space,
\[
 \sum_{S}\widehat F_{ij}(S)^2=\mathbb E_{\rm sample}F_{ij}^2\le 4H^2.
\]
Granularity implies that the union of the nonzero supports contains at most \(k=\min(n,4d\,4^d H^2)\) variables. This holds for **every** score, even ones indexed by exponentially many different intervals. When \(H=0\) it already certifies that all scores vanish. Degree zero and an empty public cube have a single evaluation.

For the second stage, use hashes \(h_a:[n]\to\mathbb F_q\). Interpret a variable index \(i\) as the coefficients of a binary polynomial \(p_i\) of degree less than \(\lceil\log_2(n+1)\rceil\), and set \(h_a(i)=p_i(a)\). Take a binary field size \(q>k^2\lceil\log_2(n+1)\rceil\), within a factor two of this threshold. Every subset of at most \(k\) indices is injected by some \(h_a\), since each difference \(p_i-p_j\) is nonzero and the union of its roots has size below \(q\). A field of this size can be constructed by enumerating and testing monic binary polynomials of degree \(\log_2 q\) for irreducibility, with a polynomial cost in \(q\).

For each hash, test all raw assignments of the form \(x_i=y_{h_a(i)}\) with \(y\in\{0,1\}^{q}\) of Hamming weight at most \(D=d(3H+1)\). Suppose some score violates the universal promise. Choose a hash injecting its relevant variables. The substituted score \(F'\) still violates the promise at some \(y\). The polynomial
\[
G(y)=\prod_{a=-2H}^{H}(F'(y)-a)
\]
is therefore nonzero as a function on the Boolean cube and has multilinear degree at most \(D\). A nonzero degree-\(D\) polynomial is nonzero at a point of Hamming weight at most \(D\). Indeed the evaluation at the indicator of a monomial's support sums the coefficients of its subsets, and the coefficients are recovered in order of support size. Thus one of the actual rank tests fails. No enumeration of abstract pair scores is needed.

The second number of tests is at most \(q\sum_{j\le D}\binom qj\). Here \(q\le 2^{O(d)}(H+1)^4\log(n+2)\) and \(D=d(3H+1)\). Use \((\log(n+2))^a\le (a/\mathrm e)^a(n+2)\) for \(a\ge1\) to absorb the logarithm of \(n\). This gives the claimed fixed-parameter time, and a rejected sample is a witness. The test also works without the grammar's support list by using \((n+2)^{O(d)}\) exact \(2d\)-wise independent signs for the first stage. For the randomized test, a nonzero degree-\(D\) polynomial over the cube is nonzero on at least a \(2^{-D}\) fraction. Fix variables outside an inclusion-maximal nonzero monomial, whose coefficient remains nonzero on its own cube. The same score detects an invalid rank on a \(2^{-D}\) fraction. Independent repetition gives the one-sided bound.

For an explicit list, the sharper deterministic \(2^{O((H+1)d^3)}\operatorname{poly}(L)\) bound follows by handling each pair score directly. Branch on all variables of a maximal-degree monomial of the currently restricted score, using its formal coefficients. Each branch step yields a sensitive block of size at most \(d\) at any fixed full extension of that branch, because the chosen maximal coefficient persists after fixing the outside variables. The blocks are disjoint. If the score stays in an interval of width \(3H\), it has at most \(6Hd^2\) such blocks. For either sign of change, independently toggle all increasing or all decreasing blocks with probability \(p\). The expected score is a univariate polynomial of degree at most \(d\), and its derivative at zero is the sum of the unit-or-larger changes. Markov's inequality on \([0,1]\) bounds the derivative by \(3Hd^2\) in each sign. A branch with too many rounds yields a counterexample by enumerating toggles of its first \(6Hd^2+1\) sensitive blocks. If no branch exceeds that limit, exact values on its constant leaves suffice. This makes the earlier bounded-score query argument into a rank-validation algorithm for explicit lists. For \(d=1\) every score is affine, so just maximize and minimize it by choosing each coefficient's favorable bit. [Earlier bounded-score decision tree](shared-cut-motion-obstruction.md)

## One read and two shifts already suffice for compressed hardness

Write \(U=\operatorname{clip}_{[0,N]}(q+1)\) and \(D=\operatorname{clip}_{[0,N]}(q-1)\). Start the grammar at the bottom with the word \(UD\). It has signed sum zero, minimum prefix zero and peak one. Suppose the already constructed suffix-clause word \(W\) has signed sum zero, minimum zero and peak \(h\ge1\).

For a literal with truth bit \(b\), surround one reference to \(W\) by \(UU\) before and \(DD\) after when \(b=1\). When \(b=0\), surround it by \(UD\) on both sides. The first pair has a single guarded second edge. The last pair has a single guarded first edge. The resulting word has net sum zero and minimum zero in both cases. Its peak is \(h+2b\). Concatenate these excursions for the at most three literals of the next clause. The new peak is \(h+2[\text{clause true}]\). The grammar references the same child word for every literal. Hence \(m\) nonempty clauses give a grammar of \(O(m)\) concatenations and terminals (each stores at most one raw bit index), peak
\[
 1+2\,\#\{\text{satisfied clauses under } x\},
\]
and net zero. The expanded horizon can be exponential. Its binary address length is \(O(m+1)\), and finding a letter takes polynomial time by following child lengths along that address.

For \(m\ge1\) take \(N=2m+2\). The rank formula for saturated shifts yields
\[
 \operatorname{rank}=2+2\,\#\{\text{unsatisfied clauses under }x\}.
\]
The start 0 returns to 0 safely when the terminal forbidden state is \(N\), and all inputs have rank at least two. Universal rank at least three is exactly unsatisfiability. The grammar is built from the given CNF, before choosing any assignment, and uses the same local rules for every \(x\) of that CNF. This is a reduction between decision problems on descriptions. The individual assignment evaluator remains polynomial. Under ETH and sparsification, sparse 3-SAT with \(m=O(n)\) precludes \(2^{o(H)}\operatorname{poly}(L)\) for cap \(H=2m-1\). [Impagliazzo, Paturi and Zane](https://doi.org/10.1006/jcss.2001.1774)

## Why label evaluation stays easy

For fixed raw \(x\), a composition of clipped translations is specified by its total shift and its two image endpoints. To combine a block with a following map, add the shifts and map both old endpoints through the following block. This works even when the endpoints coincide. A grammar evaluation maintains these three integers and the length at each node. The bit lengths of cumulative shifts and node lengths are polynomial in the grammar description. A suffix begins inside at most one descendant at each recursion level, with at most one complete sibling appended. The same summaries evaluate it in polynomial time. Given state and layer, test the suffix endpoint against the forbidden state circuit. On safe graphs this backward label is coherent for all starts. This is an ordinary circuit with raw data, layer and state ports and no rank advice. The classical compressed word algorithm for a fixed monoid already evaluates one value per grammar node. Here the state width can be exponential and the necessary summaries have only polynomially many bits. [Lohrey on compressed word evaluation](https://www2.informatik.uni-stuttgart.de/fmi/ti/veroeffentlichungen/pdffiles/Lohrey2006siam.pdf)

[RankSampleCore.lean](RankSampleCore.lean) checks the two-sided window-score equivalence, the granular support bound, and `finite_range_of_low_weight_tests`. The last theorem proves that a multivariate integer polynomial on the Boolean cube takes values in a finite set \(B\) everywhere if it does so on the assignments of Hamming weight at most \(\deg(p)|B|\). The combined `window_tests_on_low_weight` theorem deduces all pairwise overlap inequalities from the samples of Hamming weight at most \(d(3H+1)\), assuming only the anchor and the individual width checks on that same sample. [CompressedShiftExcursions.lean](CompressedShiftExcursions.lean) checks the shared excursion peak and the full clause-count formula. Grammar evaluation, the finite-field sampling family, and the reductions in complexity classes are written arguments.
