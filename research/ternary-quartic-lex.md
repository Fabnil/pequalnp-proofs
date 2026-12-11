# Quartic lexicographic endpoints over F3 on eight states

An ordered binary-clock word on eight states over \(\mathbb F_3\) with joint degree at most four can return the designated bit of the lexicographically greatest satisfying assignment of signed exactly-one constraints. On the displayed family this endpoint problem is \(\Delta_2^{\mathsf P}\)-complete. The same decoder, with one designated constraint, makes it NP-complete on that subfamily to distinguish full product rank one from two. Every raw address acts by a nondecreasing map of the eight states.

## Decoder

Write the clock fields in decreasing significance as \((a,\alpha,r_0,r_1,\ldots,r_h)\). The candidate word \(a\) ends in one designated bit \(o\). Let \(L_i(a)=0\), for \(1\le i\le h\), be the linear equations of a candidate verifier over \(\mathbb F_3\). For a signed exactly-one clause, \(L_i\) is the sum of the three Boolean literal values minus one. The integer sum is between zero and three, so its residue is one exactly when the integer sum is one. Put
\[
B(a,r)=\sum_{i=1}^h (r_i-r_0)L_i(a).
\]
The first and last challenges have \(B=0\). A valid candidate has \(B=0\) at every challenge. An invalid candidate has a nonzero challenge by taking \(r_0=0\) and selecting one failed equation. Complementing every challenge bit sends \(B\) to \(-B\), so an invalid candidate sees both residues \(1\) and \(2\).

Write the raw state bits in decreasing significance as \((G,U,V)\). Set \(A_e(x,y)=xy+e(x+y-2xy)\), which is AND for \(e=0\) and OR for \(e=1\). The output polynomials are
\[
\begin{aligned}
G'&=(1-\alpha)G+\alpha A_o(G,U),\\
U'&=(1-\alpha)A_{1-o}(U,V)+\alpha(1-o),\\
V'&=\bigl(B+o+\alpha(1-2o)\bigr)^2.
\end{aligned}
\]
Each has joint degree at most four. The scalar inside the square is quadratic, and squares in \(\mathbb F_3\) are Boolean. The other two rows select Boolean AND and OR operations. For validation \(\alpha=0\), \(G\) is preserved and \(U'\) is nondecreasing on the old pair \(UV\). For the latch \(\alpha=1\), \(G'\) is nondecreasing on \(GU\) and the lower suffix is constant. These facts give numerical order on the whole raw chain on every clock address. The decoder has an explicit polynomial-size coefficient list and the horizon is \(2^{|a|+h+2}\), supplied in binary.

## Candidate and product effects

The candidate enters validation with \(U=V=o\). For \(o=0\), the validation operation on \(U\) is OR, and the incoming bit \(V=B^2\) is one just at nonzero challenges. For \(o=1\), the validation operation is AND, and \(V=(B+1)^2\) is zero just at residue \(B=2\). In either case the first bad challenge moves \(U\) from \(o\) to \(1-o\), and the new value persists. A bit written at one challenge is used at the following letter. The final challenge has \(B=0\), so all detecting challenges are used before the latch. The latch therefore sees \(U=o\) exactly for a valid candidate. For an invalid candidate this conclusion holds from arbitrary entering \(U,V\), since a detecting challenge forces \(U=1-o\) even then.

At the first latch letter, \(A_o(G,U)\) writes \(o\) to \(G\) for a valid candidate and keeps \(G\) otherwise. All subsequent latch letters keep \(G\), because the latch sets \(U'=1-o\). At the last latch challenge \(B=0\), so \(V'=1-o\) as well. The next candidate has opposite \(o\) in lexicographic order. Thus the displayed initialization for validation propagates exactly. Start at \((0,0,0)\). The top state bit at the horizon is the designated bit of the last valid candidate, with default zero.

For the exact rank reduction, include the equation \(o=1\). The first candidate has \(o=0\) and is invalid. It preserves every initial \(G\) and puts both lower bits in the valid boundary code, even from arbitrary initial lower bits. The only possible overwrites in the word set \(G\) to one. Any satisfying assignment makes the product constant. If none exists, every initial top bit survives, while the lower suffix at the horizon is \((0,0)\) because the last candidate has \(o=1\). Accordingly the full image is \(\{4\}\) on positive instances and \(\{0,4\}\) on negative instances. Satisfiability on this family is NP-complete by the classical exactly-one satisfiability problem. Adding a fresh variable pinned to one preserves satisfiability. [Schaefer, *The Complexity of Satisfiability Problems*](https://www.khoury.northeastern.edu/home/lieber/courses/csg260/f06/materials/papers/max-sat/p216-schaefer.pdf)

## Ordered oracle transcripts

Let a deterministic polynomial-time SAT-oracle machine have its reply bits as the most significant candidate fields. Verify the guessed computation, certify every guessed yes answer, and require \(o\) to equal the resulting decision bit. Unused reply positions are padded with zero. After any truthful prefix, a yes reply has a feasible completion exactly when the next SAT query accepts. Feasible completions can guess no for all later queries. Thus the greatest feasible reply transcript is truthful. Place the certificate and auxiliary variables between the reply bits and \(o\). The choice of those variables has no effect on \(o\) once the reply transcript is fixed.

The verifier can be compiled to signed exactly-one equations while keeping the meaning of all specified variables. First use Tseitin clauses with the required output and repeat literals to pad short clauses. A clause \(\ell_1\lor\ell_2\lor\ell_3\) holds exactly when there exist Boolean \(s_i,t_i\) satisfying
\[
\operatorname{One}(s_1,s_2,s_3),\qquad
\operatorname{One}(s_i,\neg \ell_i,t_i)\quad(1\le i\le3).
\]
The selectors choose one true literal. An unselected literal admits its slack bit regardless of truth. This transformation preserves the existential projection on the fixed original variables. Each signed exactly-one constraint is linear in the raw candidate bits over \(\mathbb F_3\).

Applying the decoder to these transcripts yields \(\Delta_2^{\mathsf P}\)-hardness on eight states. On the verifier-defined family, NP prefix-extension queries recover the greatest valid candidate, giving the matching upper bound. The endpoint theorem uses a word for each supplied machine input.

## Other odd prime fields

For any fixed odd prime \(p\), keep the same eight states and use a separate challenge bit \(r_{i,c}\) for every equation \(i\) and \(c\in\mathbb F_p^\times\). Replace \(B\) by \(\sum_{i,c} c(r_{i,c}-r_0)L_i(a)\). The first and last challenges are still zero, and a failed equation gives every nonzero residue by a suitable unit challenge. Replace the square in \(V'\) by the power \(p-1\). This makes the output the nonzero indicator. In particular an invalid candidate sees \(B=-1\), the value needed by the \(o=1\) test. Exactly-one constraints are still linear and faithful because the integer sum of three literal values is between zero and three. The arguments give the same eight-state endpoint and rank hardness at joint degree \(2(p-1)\) for every fixed odd \(p\).

Lean verifies the field identities, the order of all physical letters, the delayed validation recurrence, and the first-latch and failed-candidate effects. The reductions, explicit degree and clock bounds, and the resulting rank and endpoint complexity claims are proved above. [Lean](TernaryQuarticLex.lean) · [Axiom audit](ternary-quartic-lex-audit.log)
