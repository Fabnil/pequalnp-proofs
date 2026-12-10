# Four ordered states suffice for rank-three endpoint ETH hardness

Assume the Exponential Time Hypothesis. Exact endpoint evaluation on a four-state ordered chain has no algorithm with time \(N^{o(d)}\) on the supplied instances with \(d=\Theta(\log N)\). A transition is an arbitrary table in \(d\) affine clock bits and one quadratic clock bit. The interval is the complete binary clock, fixed independently of the answer and of all candidate values. All transition maps lie in a set of five fixed nondecreasing idempotents, each of rank at most three. A reflected second pass gives the same bound for a probe forced in every coherent cut of a safe graph.

This is a single-instance reduction. The explicit coefficients of the quadratic clock depend on the formula. It uses the clipped selector of the [earlier ETH reduction](clipped-motif-eth-bound.md), with a four-state monitor in place of the growing ordered code bands.

## Selectors and a fixed terminal interval

Use \(g\) groups. Group \(b\) has \(h_b\) choices with bits
\[
 0=\chi_{b,0},\quad\chi_{b,1},\ldots,\chi_{b,h_b-1},\quad \chi_{b,h_b}=1.
\]
List clock bits from least to most significant. For each \(j=1,\ldots,h_b\) insert an address bit with quadratic-clock coefficient \(\chi_{b,j}+\chi_{b,j-1}\), then a guard address bit of coefficient zero. After the final guard insert a helper field of \(e=1+\lceil\log_2(g+1)\rceil\) bits of coefficient zero. Then insert boundary bit \(p_b\), with coefficient one. Write \(u\) for the whole low address and \(Q(a,u)\) for the sum of these coefficients times the corresponding address bits, where \(a\) is the affine parameter after substitution. The clock is bilinear plus affine because every \(\chi_{b,j}\) is affine in \(a\).

The number \(A\) has zeros at the boundary positions and ones elsewhere. At every address define \(b(u)\) as the largest set boundary index, or zero when all boundary bits vanish. This is an arbitrary table function of the \(g\) boundary bits, included as affine channels. The suffix from \(A+1\) consists of the \(g\) dyadic pieces whose highest set boundary index identifies the piece. In piece \(b\) the high address bits above \(p_b\) equal those of \(A\), \(p_b=1\), and the lower bits are free. At \(A\) all boundary bits vanish. The suffix is fixed by the lengths of the groups.

Use an \(e\)-bit affine field \(C(u)\), with \(e-1\) low code bits and one tag bit. Choose distinct nonzero untagged identifiers \(\gamma_b\). Assign a carry code \(\mu_i=\gamma_b\) to each guard of group \(b\). Every nonguard code is tagged, including every boundary code. In each helper field the codes start at the tag vector and successively add the \(e-1\) low basis vectors. Set the coefficient of address bit \(i\) in \(C\) to \(\mu_i+\mu_{i-1}\), with \(\mu_{-1}=0\). At an increment with carry \(i\), the difference of \(C\) equals \(\mu_i\). In a helper field the first coefficient has tag one, since the preceding bit is a guard, and the remaining coefficients are the low basis vectors. Thus for every internal guard carry in piece \(b\), its higher free helper bits span all of \(C\) and do not change \(Q\).

Let \(D\) be the largest numerical \(C\)-value and \(K_b=1+(g-b)\pmod 2\). The forbidden adjacent pair within piece \(b\) is
\[
 (C_{\rm old},Q_{\rm old})=(D,K_b),\qquad
 (C_{\rm new},Q_{\rm new})=(D\mathbin{\oplus}\gamma_b,K_b+1).
\]
These patterns cannot occur across two positive pieces. Indeed if the receiver is in piece \(b>0\) and the two \(C\)-values have the indicated difference, the carry is at a guard of group \(b\). It leaves \(p_b\) and all higher boundary positions unchanged. The predecessor is therefore also in piece \(b\).

At a guard for choice \(j\) of group \(b\) the scalar difference is \(\chi_{b,j}\), by telescoping through the lower bits flipped by that carry. Each completed earlier group contributes zero because its increments sum to one and its boundary coefficient adds one. In piece \(b\), the old scalar value is \(K_b+\chi_{b,j}\) plus the sum on the later free bits of the same group. Here \(K_b\) accounts for the group boundary and the nonboundary sums of all later groups. If \(\chi_{b,j}=0\), the quadratic bits cannot form the forbidden pair. If \(\chi_{b,j}=1\), the pair occurs exactly when at least one later free coefficient is nonzero: choose its low-field contribution to make the old scalar \(K_b\), then use helpers for \(C_{\rm old}=D\). Those later coefficients are all zero exactly when every later \(\chi_{b,j'}\) is one. The suffix is thus free of forbidden pairs exactly when every group is a monotone string from zero to one, encoding one choice.

## A four-state monitor

Take states \(0<1<2<3\). State \(3\) is a previously found winner. In a positive piece, state \(0\) denotes a dead candidate. States \(1,2\) denote a live candidate, with state \(1\) meaning that the preceding label was the required predecessor \((D,K_b)\).

On a slot with \(b=0\), use \((2,2,2,3)\), resetting every nonwinner. On a slot with \(b>0\), set the live output to \(1\) when \((C,Q)=(D,K_b)\) and to \(2\) otherwise. Map \(0\) to \(0\), \(2\) to the live output and \(3\) to \(3\). Map \(1\) to \(0\) on the receiver label \((D\mathbin{\oplus}\gamma_b,K_b+1)\) and to the live output otherwise. The receiver label differs from the predecessor label, so this test map is \((0,0,2,3)\). The two non-test maps are \((0,1,1,3)\) and \((0,2,2,3)\). These and the reset are four fixed nondecreasing idempotents with at most three images.

The slot \(A\) is the final slot with \(b=0\), so no earlier behavior matters to a nonwinner. It starts the actual suffix in state \(2\). The first suffix letter maps state \(2\) to its live output, regardless of its label. Induct along the suffix. A live state records exactly the preceding match indicator, and is killed exactly on a forbidden pair. There is no spurious kill at a piece boundary by the carry argument. A dead state remains \(0\) through the suffix.

Place the entire low cube in phase zero and repeat the idempotent latch \((0,3,3,3)\) throughout phase one. In decreasing significance the address fields are parameter \(a\), one phase bit and low address \(u\). Every nonwinner entering an \(a\)-block leaves at \(3\) exactly when the parameter supplies a consistent selector and at \(0\) otherwise. State \(3\) is fixed throughout. The full binary interval enumerates every parameter exactly once and the endpoint from \(0\) is \(3\) precisely when some parameter succeeds. No parameter or cutoff is supplied to the endpoint solver.

## Size, ETH and the safe probe

For a sparse 3-CNF with \(m\) clauses, group the clauses into \(g=\lceil\sqrt m\rceil\) chunks. Each chunk involves at most \(3\lceil m/g\rceil\) variables. Enumerate its satisfying assignments and pad each nonempty list by repetitions to \(h_b=2^{3\lceil m/g\rceil+g}\). Handle an empty list as an immediate negative instance. The chosen assignment bit of a variable in group \(b\) is the affine sum of that bit in the \(j\)-th choice, weighted by the increments \(\chi_{b,j}+\chi_{b,j-1}\). Impose affine equality on all copies of shared variables. Gaussian elimination supplies an affine parametrization (or detects inconsistency). For a monotone selector there is exactly one nonzero increment, so feasible selectors exactly encode mutually consistent local satisfying choices.

There are \(q=\sum_b (2h_b+e+1)\) low address bits. The explicit coefficient data and table over the \(g+e+1\) ordinary affine profile bits have length \(N=2^{\Theta(\sqrt m)}\) and are produced in \(2^{O(\sqrt m)}\) time. In particular \(\log N=\Theta(g)\), the profile dimension is \(d=g+e+1=\Theta(g)\), and the query interval endpoints are binary strings of length polynomial in \(N\). An \(N^{o(d)}\)-time algorithm would run in \(2^{o(m)}\) on the resulting instances, contradicting sparse ETH. This is a subexponential reduction establishing the ETH time bound, without claiming conventional polynomial-reduction NP-hardness.


## Dependence on the number of affine channels

The construction also rules out time \(f(d)N^{o(d)}\) under ETH, for any computable \(f\), when the running-time bound is required for all profile dimensions. Use any \(1\le g\le\sqrt m\). The same padding and coefficient construction take \(2^{O(m/g+g)}\operatorname{poly}(m)\) time and bits, while \(d=g+O(\log(g+1))\). Choose \(g=g(m)\) tending to infinity sufficiently slowly that the \(f(d)\) factor is at most \(2^{\sqrt m}\). This choice can be made in subexponential time by evaluating \(f\) on increasing group counts within a total \(2^{\sqrt m}\) simulation budget and retaining the largest verified initial segment with acceptable values. Every fixed segment eventually fits. Then both the construction and the claimed evaluation would cost \(2^{o(m)}\), since \(\log N=O(m/g)\). This parameterized statement uses possibly smaller \(d\) than the balanced logarithmic-profile construction.

## A safe forced readout

For the safe graph, add one most significant affine bit. In its first half run the pass above. In its second half run the same clock with every letter conjugated by \(x\mapsto3-x\). If the first pass product is \(F\), the second is the reflected \(F\); reflection preserves order, idempotence and rank. Take initial state \(0\), terminal taboo \(\{3\}\), and probe state \(3\) at the first layer of the second pass. If there is a successful parameter, the start reaches the probe and its reflected continuation ends at zero. Otherwise the start reaches zero, stays safe through the reflected pass because \(F(3)=3\), and the hypothetical probe reaches the taboo because \(F(0)=0\). Thus in both cases the graph is safe and every coherent cut labels the probe by the correct answer. Its address is the single high reflection bit followed by zeros.

## Every letter can have rank exactly three

Insert a least significant phase bit into the address and replace each old letter by two factors. Repeat each rank-three idempotent twice. Replace the reset by \((1,1,2,3)\) followed by \((0,2,2,3)\). Replace the latch by \((0,2,2,3)\) followed by \((0,1,3,3)\). Both ordered two-factor products are the original letters. The expanded endpoint construction again uses five fixed nondecreasing idempotents, now all of rank exactly three. The quadratic bit ignores the new phase bit, the affine profile gains one bit, and the binary interval is still the full clock. In the forced probe construction conjugate the corresponding factors in the reflected pass. The phase-zero probe at its start observes the same state as before. [Lean factorization](RankThreeClockFactors.lean)

The proof is textual. The [Python replay](check-selector-width-four.py) exhausts the eight parameter values of two small selector groups, all \(262{,}144\) clock slots in each candidate, and verifies both reflected outcomes including an unsatisfiable affine slice.

[Three-state algorithm](three-state-log-profile-polynomial.md) gives the matching smaller-width case, and [packed five-state probes](shared-five-state-clipped-probes.md) give one common graph for every input of a fixed verifier.
