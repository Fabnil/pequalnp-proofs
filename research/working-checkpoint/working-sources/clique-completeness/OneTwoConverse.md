# From \(\mathrm{KSAT}(3)\in\mathrm{P/poly}\) to exact one–two optimizers

Let \(q\in\mathbb N[X]\) witness \(\mathrm{KSAT}(3)\in\mathrm{P/poly}\). Then
\(\mathrm{OneTwoOptimizers}(p)\) holds for
\[
R(X)=1632(X+1)^4,\qquad p(X)=4X+3+4X(q\circ R)(X).
\]
The optimizer has error \(0\). The argument uses the degree-three assumption on the board and works at every girth.

## A fixed-length threshold instance

Fix a satisfiable board \(B\), with \(T=|B|\), and number its input ports \(1,\ldots,T\). The empty board has optimum zero and uses a single constant gate. For \(T>0\), set \(M=2T\). Write a weight as \(1+x_i\), where \(x_i\in\{0,1\}\).

For each \(k\in\{1,\ldots,M\}\), construct a 3-CNF \(\Phi_{B,k,x}\). Use distinct, densely numbered variables
\[
x_i,\ y_i,\ z_i\quad(1\le i\le T),\qquad
R_{a,j}\quad(0\le a,j\le M),\qquad
A_{a,j}\quad(1\le a,j\le M),\qquad
u_j\quad(1\le j\le M).
\]
The \(y_i\) are the selected triples. For every incident coordinate label in each shore, put one positive clause on the corresponding fiber of \(y\)'s, and \(\neg y_i\vee\neg y_{i'}\) for each unordered pair in that fiber. Each fiber is nonempty and has size at most three. This imposes the clauses of \(\mathrm{perfectCNF}(B)\) on the \(y\)'s.

Pin the \(x_i\)'s to the supplied weight bits with unit clauses. Enforce \(z_i=y_i\wedge x_i\) by three clauses. Let \(b_1,\ldots,b_M\) list \(y_1,\ldots,y_T,z_1,\ldots,z_T\). Use units \(R_{a,0}\) for \(0\le a\le M\) and \(\neg R_{0,j}\) for \(1\le j\le M\). For all \(1\le a,j\le M\), encode
\[
A_{a,j}\ \leftrightarrow\ b_a\wedge R_{a-1,j-1},
\qquad
R_{a,j}\ \leftrightarrow\ R_{a-1,j}\vee A_{a,j}.
\]
Here \(c\leftrightarrow(v\wedge w)\) uses
\((\neg v\vee\neg w\vee c)\), \((v\vee\neg c)\), \((w\vee\neg c)\).
The OR equivalence uses \((v\vee w\vee\neg c)\), \((\neg v\vee c)\), \((\neg w\vee c)\).
Finally, pin \(u_j\) to \([j=k]\) with a unit clause and add \(\neg u_j\vee R_{M,j}\) for every \(j\). The guard units let every threshold use the same literal addresses and clause lengths.

Induction on \(a\) gives \(R_{a,j}=[j\le\sum_{p=1}^{a}b_p]\). The base row and the column \(j=0\) follow from their units. For \(j>0\), the recurrence accepts when the first \(a-1\) bits already meet \(j\), or when \(b_a=1\) and they meet \(j-1\). These alternatives are equivalent to meeting \(j\) after \(a\) bits. All variables determined by the gates have a unique extension from the pinned \(x\)'s and chosen \(y\)'s, by this same row order.

For a valid \(y\), the total is \(\sum_a b_a=\sum_i(1+x_i)y_i\), its weighted cover score. Thus
\[
\Phi_{B,k,x}\text{ is satisfiable}
\quad\Longleftrightarrow\quad
\exists y\in\mathrm{PerfectCovers}(B),\qquad \sum_i(1+x_i)y_i\ge k.
\]
In the reverse direction, assign the gates by the recurrence and assign every guard its pinned value. In the forward direction, the fiber clauses give a valid cover and the active guard forces the threshold. All clauses have width at most three. By PEqualNP.Library.L026, the word Search.encodeCNF applied to \(\Phi\) is in Search.KSAT 3 exactly when \(\Phi\) is satisfiable.

The number of variables is \(3T+(M+1)^2+M^2+M=8T^2+9T+1\). Each fiber of size \(a\in\{1,2,3\}\) contributes \(1+\binom a2\le 4a/3\) clauses, and the sums of fiber sizes over the three shores total \(3T\). Thus the board clauses number at most \(4T\). The pins, \(z\) equivalences, base row and column, recurrence, and guards give respectively \(T,3T,4T+1,24T^2,4T\) further clauses. There are at most \(24T^2+16T+1\) clauses in all.

Order the clauses once for the fixed board. An encoded literal at address \(v\) uses \(4+2|\operatorname{bits}(v)|\) bits, and a clause has a two-bit terminator. The encoder puts the polarity in the second bit of the literal. Therefore the word length \(L_B\) is independent of \(x\) and \(k\). Every encoded bit is a board-fixed constant, a guard sign fixed by \(k\), or the raw weight bit \(x_i\) at the sign of its pin. Dense variable IDs keep the word length independent of the magnitudes of the original coordinate labels.

With \(V=8T^2+9T+1\) and \(C=24T^2+16T+1\), use \(|\operatorname{bits}(v)|\le v+1\le V\) for a dense address \(v<V\). Then
\[
L_B\le C(14+6V)\le 24(T+1)^2\cdot68(T+1)^2=R(T).
\]
The count with the actual binary lengths is \(O(T^2\log(T+1))\).

## Realization and description bound

Take the SAT circuit at length \(L_B\), with \(g\le q(L_B)\) gates. Instantiate it for each \(k\) by the above projection of the weights. Real input gates read the \(w_i\), and a one-reference affine gate with bias \(-1\) and coefficient \(1\) produces \(x_i=w_i-1\). Two constant real gates supply \(0,1\). These \(2T+2\) gates are shared across all instantiations.

For each \(k\), translate the Boolean gates in their evaluation order. Read any raw Boolean input bit by a reference to its projected bit or constant. Translate binary AND/OR to minimum/maximum on \(0,1\), unary AND/OR to a one-reference affine copy, and NOT to Gate.neg of its first input. Empty AND/NOT give \(1\), and empty OR gives \(0\). Reference an earlier gate in the same copy when it exists. A reference past the current Boolean stock resolves to the initial zero wire, as Circuit.wires uses getD with default false. Resolve the output with the same rule at the end of its copy. Induction over a copy's gates identifies all realized values with the Boolean trace. The typed earlier references fit ExplicitReal.Gate, including when the PPoly decider has forward or out-of-range references in its Boolean source.

Use one last affine gate to sum the \(M\) threshold answers with coefficient \(1\). A satisfiable board has a finite nonempty set of scores. Its maximum \(s_x\) is an integer between \(0\) and \(M\). The answer at \(k\) is \([k\le s_x]\), so the final sum is \(s_x\). A maximizing cover supplies the witness in ApproximatesOneTwo with error \(0\).

Set \(A=Mg\). There are at most \(2T+3+A\) gates. The reference count is at most \(T+2A+M=3T+2A\). The only rational parameters are \(-1,0,1\), with two per input-bit affine gate, one per constant, at most two per simulated Boolean gate, and \(M+1\) at the output sum. Each denominator is one. Hence the denominator-bit sum is at most \(4T+3+2A\), and every numerator has absolute value at most one. All fields of DescriptionBound hold at \(4T+3+2A\le p(T)\), using polynomial_eval_mono for \(q\) and \(L_B\le R(T)\).

## Lean reuse

- PolynomialCliqueTransfer.lean defines OneTwoOptimizers and proves polynomial_eval_mono.
- EncodingFacts.lean exposes PEqualNP.Library.L026 and PEqualNP.Library.SearchHelpers.encodeCNF_injective. The threshold test uses injectivity when reconciling the formula it constructs with the existential formula in KSAT.
- ../sparse-degree/TraceFormula.lean has checked local AND/OR Tseitin clauses and occurrence counting. PEqualNP.SparseDegree.TraceFormula.satisfies_iff, computed_correct, and unique_satisfying_trace can be reused after flattening its typed formula to Search.CNF. The two three-clause equivalences above also admit finite Boolean proofs directly in Search.CNF.
- satisfies_cover_iff characterizes board validity by exact-one fibers. PerfectCover.perfectCNF B uses the labels incident to \(B\).
- ../bounded-description/ExplicitSuffix.lean supplies the checked Fin.addCases layout and default-zero reading argument via graft, eval_graft_prefix, and eval_graft_tap. Its instruction type contains min/max, copies, and constants. The same proof pattern handles Gate.neg and the final sparse affine sum.

The finite reduction and bounds above are mathematical proofs. The Lean formalization of the converse is pending.
