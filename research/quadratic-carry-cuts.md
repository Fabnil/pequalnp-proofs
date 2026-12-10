# SAT for ordered packets of rank at most four under one quadratic clock

There is a polynomial-time reduction from CNF satisfiability to exact endpoint evaluation for a binary horizon on an ordered chain. Every letter has rank at most four and is specified by an affine profile of logarithmic size and one joint quadratic clock bit. The chain itself has polynomial width, and both the map and its complete image are explicitly computable from the profile and the quadratic bit. The same reduction gives a safe graph and a probe whose label is the SAT answer in **every** coherent cut. In this rank-four result the graph description is allowed to depend on the formula. A rank-five construction below uses one graph for all formulas of each length.

Here a letter is an arbitrary polynomial-time table lookup in the affine profile and the quadratic clock bit. There is no joint degree bound on the full state/clock transition map. The construction uses genuinely different profiles, unlike a fixed pair of alternating maps.

## A carry test for an assignment literal

Let the input have \(n\ge 1\) variables and \(m\ge 1\) clauses. Initially regard the high clock bits \(H_0,\ldots,H_{n-1}\) as a fixed parameter. The associated assignment is
\[
Y_i=\sum_{j=0}^{i} H_j\quad\text{in }\mathbb F_2.
\]
This is a bijection on the \(n\)-bit cube. A scan has free low-address fields \((z,v,u)\), in decreasing significance, where \(z\) is one bit, \(u\) has \(n\) bits and \(v\) has \(k+1\) bits with \(k=\max(1,\lceil\log_2 n\rceil)\). Number the bits of \(u\) and \(v\) from low to high. Put
\[
Q(H,z,v,u)=z+\sum_j H_j u_j.
\]

Use an affine profile with a \((k+1)\)-bit field \(C(u,v)\). Let \(\mu_i=(0,\operatorname{bin}_k(i))\) for \(0\le i<n\) and \(\mu_{-1}=0\). The coefficient of \(u_i\) is \(\mu_i+\mu_{i-1}\). The coefficients of \(v\), from low to high, are the tag vector \((1,0)\) followed by a basis of the untagged coordinates. Their full span allows every \(C\) for each fixed \(u\). Write \(M=2^{k+1}-1\) for the largest numerical profile in this field. If the transition from one scan address to the next carries into bit \(i\) of \(u\), then
\[
C_{\rm old}+C_{\rm new}=\mu_i,\qquad Q_{\rm old}+Q_{\rm new}=Y_i.
\]
A carry into \(v\) or \(z\) has tagged profile difference and therefore cannot imitate \(\mu_i\). Thus the consecutive label pattern
\[
(C_{\rm old},Q_{\rm old})=(M,1),\qquad
(C_{\rm new},Q_{\rm new})=(M\mathbin{\oplus}\mu_i,1\mathbin{\oplus}b)
\tag{1}
\]
can occur only for carry \(i\) with \(Y_i=b\). Conversely, if \(Y_i=b\), choose \(u\) with exactly the required carry class (lower bits one and bit \(i\) zero). Choose \(v\) to make \(C_{\rm old}=M\), and \(z\) to make \(Q_{\rm old}=1\). The carry stays within \(u\), so this placement realizes (1) within the scan.

## Monotone scanner

Use numerical states \(0,1,\ldots,W\), with \(R=2(M+1)\), \(S=R+1\), and \(W=R+2\). State zero denotes a failed assignment, \(S\) a currently satisfied clause, and \(W\) a success already found in some assignment. States \(1,\ldots,R\) denote a live assignment whose current clause is still unsatisfied. They encode the last scan label as
\[
s(C,q)=1+2\operatorname{num}(C)+q.
\]
At a scan slot declare the current label selected if for at least one literal \((i,b)\) in the current clause it has \((C,q)=(M\mathbin{\oplus}\mu_i,1\mathbin{\oplus}b)\). The transition fixes \(0,S,W\), sends all middle states to \(s(C,q)\), except that the maximum middle state \(R\) goes to \(S\) when the current label is selected. This exception is an upper threshold on the middle states. In all cases the map is nondecreasing and its image is contained in \(\{0,s(C,q),S,W\}\).

Start a clause by sending the positive nonwinning states to state 1, while preserving \(0,W\). The first scan slot takes place at \((z,v,u)=0\); its preceding state 1 is strictly below \(R\), so it cannot falsely satisfy the clause. Until entering \(S\), the live trajectory records the previous slot's label exactly. The previous label is \((M,1)\) precisely when its middle code is \(R\). By (1), a live scan reaches \(S\) exactly when the clause is true under \(Y\). Finish the clause by sending all states below \(S\) to 0 and preserving \(S,W\). Each of these start and finish maps is idempotent, nondecreasing, and has rank at most three. A failed assignment stays failed across subsequent clauses, and a winner stays a winner.

In decreasing significance the full clock fields for a pass are
\[
(H, j, \rho, z, v, u).
\]
Here \(j\) is a binary clause index with space for \(0,\ldots,m+1\), and \(\rho\) is a two-bit phase. In block \(j=0\) every letter starts an assignment by sending all states except \(W\) to 1 and fixing \(W\). For \(1\le j\le m\), phase zero starts the clause, phase one scans it, and phases two and three finish it. At \(j\ge m+1\) every letter finishes the assignment by sending states below \(S\) to 0 and states \(S,W\) to \(W\). Both assignment boundary maps are nondecreasing, idempotent, and of rank at most two. Idempotence permits full, exponentially long boundary phases specified by the short profile alone. The full affine profile is \((j,\rho,C)\), with \(\rho\) in its actual clock coordinates, and has \(O(\log(n+m))\) bits.

Within each fixed \(H\), a live assignment survives every clause precisely when it satisfies the CNF. Its last phase writes \(W\) for success and 0 otherwise. Since later assignment blocks always fix \(W\), the pass endpoint starting at 0 is \(W\) iff the formula is satisfiable and 0 otherwise. On the other hand the pass fixes \(W\) regardless of the formula. The width \(W+1\) is \(O(n)\), and the binary clock uses \(2n+O(\log(n+m))\) bits. The decoder can tabulate its polynomially many profiles and two clock values directly from the formula. This proves uniform NP-hardness even when **both** quadratic alternatives always have rank at most four.

## A probe forced in every coherent cut

Write \(F\) for the pass product, and let \(J(x)=W-x\). Concatenate one pass with a second pass in which each letter \(f\) is replaced by \(J\circ f\circ J\). The second product is \(J\circ F\circ J\). Reflection twice preserves nondecreasingness and rank. A new most significant pass bit chooses the reflection by the affine profile. The quadratic polynomial is unchanged.

The start is 0 and the only terminal taboo is \(W\). Probe state \(W\) between the two passes, at a binary address independent of satisfiability.

- If the formula is satisfiable, the first pass reaches the probe. Its second-pass endpoint is \(J(F(0))=0\).
- If the formula is unsatisfiable, the first pass reaches 0, which the second pass fixes since \(F(W)=W\). Starting instead at the hypothetical probe reaches \(J(F(0))=W\), the taboo.

The instance is safe in both cases. Forward closure forces the probe label to be 1 in the first case, and forces label 0 in the second because the taboo is rejected.

## Rank three already makes parameterized rank retention NP-complete

Remove \(W\). Only the clause start, scan, and finish phases are needed. For each high parameter \(H\), take the interval from the start of clause 1 to the finish of clause \(m\), excluding the assignment start and finish. Its first phase sends every nonzero state to 1, keeps 0, and has rank two. Failure merges those two trajectories. The whole interval product has rank two precisely when \(Y\) satisfies the formula, and rank one otherwise. Each individual letter has rank at most three.

Consequently it is NP-complete to ask whether **there exists a parameter block with product rank at least two**, even with every letter of rank at most three, logarithmic affine profile, explicit polynomial width, and a clock polynomial with no pure quadratic part in the local clock coordinates. For the upper bound in this restricted problem, guess the high parameter. The quadratic bit then becomes affine in the low coordinates. A dyadic decomposition of the selected low interval and memoization by recursion depth and accumulated values of the affine profile and bit compute the exact product in polynomial time. This does not show hardness of endpoint evaluation at rank three. It shows that rank-retention searches over an unknown high parameter can be substantially harder than evaluating a product after fixing that parameter.

## One graph per input length at rank five

Fix \(n\) and list all signed triples of variables on \(n\) variables, allowing repetitions, as \(D_1,\ldots,D_d\), with \(d=O(n^3)\). Every 3-CNF on these variables is determined by a membership vector \(X\in\{0,1\}^d\). Use the same monitor to scan the universal clauses
\[
D_j\lor (X_j=0),\qquad 1\le j\le d.
\]
The clause table is now fixed by \(n\). Put \(X\) in the most significant clock field. For each tile \(X\), and for each assignment \(H\) within either pass, define a list \(Y\) consisting first of the prefix-parity assignment and then of the flags \(X_j\). Extend the low field \(u\) to cover this list and replace \(H_i\) in the clock polynomial by \(Y_i+Y_{i-1}\), with \(Y_{-1}=0\). These coefficients are affine in \((X,H)\), so the clock bit remains quadratic. Its carry differences are still the designated \(Y_i\). Helpers and profiles are constructed as before for the enlarged set of indices.

Use one global taboo state \(B=W+1\), and keep it absorbing under all letters, including the reflected second pass on \([0,W]\). This raises the maximum rank to five. In each tile, following the two passes, an additional padded phase maps 0 to 0 and every positive state to \(B\). Use a fixed two-bit pass/exit field; both remaining values can encode this same idempotent exit phase. The safe trajectory starts each tile at 0 and exits each tile at 0, by the two-pass argument. For an unsatisfiable tile the hypothetical probe instead exits to \(B\) and stays there through every later tile, reaching the terminal taboo. For a satisfiable tile the safe trajectory reaches the probe. Hence every coherent cut on this **one graph** gives the SAT membership answer for each \(X\) at the probe addressed by \((X,\text{second pass},0,\ldots,0;W)\).

The graph description, width, and address lengths are polynomial in \(n). If these graphs had polynomial-size cut circuits, composing their probes with the polynomial-time encoding of a 3-CNF as its membership vector would give \(\mathsf{NP}\subseteq\mathsf{P/poly}\). This conditional consequence concerns unrestricted circuits for the cut. The rank-four reduction above concerns uniform evaluation on a supplied graph.

## Verification scope

[Lean](CarryProbeRankFour.lean) checks the prefix telescoping and label cancellation used in the carry test, the nondecreasing scan letter, its four-output and three-output bounds, the threshold condition for promotion from a middle state, and the safety and forced probe conclusions for the reflected pass from its stated endpoint laws. The clock layout, the binary carry behavior, the recurrence over clauses and assignments, and the shared rank-five family are proved in text. [Axiom audit](carry-probe-rank-four-audit.log)
