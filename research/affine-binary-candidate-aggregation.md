# Aggregating candidates with an affine binary clock

Fix a constant width \(W\) and two nondecreasing maps \(f_0,f_1\) on the same \(W\)-element chain. A candidate \(x\in\mathbb F_2^n\) determines an entire word, with one letter for every binary address \(t\in\mathbb F_2^q\) in numeric order. Its letter is \(f_{b(x)+\sum_i a_i(x)t_i}\), where every \(a_i\) is affine over \(\mathbb F_2\) and \(b\) has degree at most two. The \(a_i\)'s and \(b\) are explicitly described. There is a polynomial-time algorithm to count the candidates whose full product belongs to any specified subset of the ordered transformation monoid. This includes testing a trajectory value or rank after the full word. The exponent in the algorithm depends on \(W\).

## A pair for the two complement choices

Write \(P Q\) for applying \(P\) and then \(Q\). At the zero-dimensional cube the two complementary products are \((f_0,f_1)\). Process the address bits from least to most significant. Each new bit doubles the word. At coefficient zero the two blocks are copies, and at coefficient one the second block complements the first. The pair of products evolves by
\[
S(P,Q)=(P^2,Q^2),\qquad T(P,Q)=(PQ,QP).
\]
After processing all \(q\) coefficients, \(b(x)\) selects the desired member.

Use the sum of the two image ranks as a nonincreasing integer potential. If \(S\) preserves it, each map restricts to a permutation of its own image. The permutation is ordered and therefore is the identity, so both maps are idempotent after this step. If \(T\) preserves the sum, the original ranks agree and both cross restrictions \(Q:\operatorname{im}P\to\operatorname{im}Q\) and \(P:\operatorname{im}Q\to\operatorname{im}P\) are bijections. Consequently \(PQ\) restricts to the ordered identity on \(\operatorname{im}Q\), and \(QP\) restricts to the ordered identity on \(\operatorname{im}P\). The new pair is again idempotent.

For an idempotent pair, \(S\) does nothing. If \(T\) preserves rank, its two cross restrictions are inverse because they both preserve ordinals. Therefore \(PQP=P\) and \(QPQ=Q\). Applying \(T\) twice restores the pair. The ranks stay unchanged throughout this two-cycle, and the remaining coefficient bits contribute only their parity.

## Count candidates without visiting them

Explore the following finite branching procedure symbolically, keeping affine constraints on \(x\).

- At a non-idempotent pair, branch on the next coefficient bit and apply \(S\) or \(T\). A preserving step reaches idempotents. Every other step spends at least one unit of rank potential.
- At an idempotent pair where \(T\) causes a rank drop, branch on the first remaining coefficient one, or on there being none. All skipped coefficients must be zero. Update once at that one.
- At an idempotent pair where \(T\) preserves rank, branch only on the affine parity of all remaining coefficients.

There are \(O(W)\) events at which a step decreases rank or reaches idempotents from a non-idempotent pair. Each event admits at most \(q+1\) choices. Thus the number of symbolic branches is \(q^{O(W)}\). The branches partition candidate space. At each terminal branch the two products are explicitly known. Split once more according to \(b(x)\), keeping the branches whose selected product belongs to the requested subset.

A terminal region is described by an affine system and at most one quadratic equation. Gaussian elimination parametrizes its affine solution space. A quadratic character sum on that space counts the choices of each truth value in polynomial time. Sum these exact counts over the disjoint terminal regions. [Quadratic block elimination](quadratic-block-elimination.md)

## Scope

This result covers affine-in-address taps whose coefficients are affine in the candidate, even if the same candidate bit supplies many different tap coefficients. In particular it applies to a single Gray-linear tap. It allows arbitrary ordered dynamics in the inner word and so is stronger than checking whether every inner letter belongs to a fixed subset. It addresses the existence, count or rank aggregation of qualifying candidates. It does not evaluate arbitrary compositions over the candidate blocks. A nonzero homogeneous quadratic part in the inner address is also outside this argument: the two halves at a new address bit can then differ by a nonconstant affine function of the lower address.
