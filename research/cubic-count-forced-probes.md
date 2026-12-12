# Fixed probes for threshold and equality of a cubic count

A safe succinct ordered graph with a joint-degree-three decoder can force the answer to a \(\mathsf{PP}\) predicate at one specified probe in every coherent cut. The construction uses a succinct initial interval and a terminal upper interval. With a singleton start, the same decoder forces a \(\mathsf C_{=}\mathsf P\)-hard equality test using the complement of a singleton as the terminal taboo. The physical state count is exponential and both address lengths are polynomial.

## The delayed complementary count

Use the two passes of the [ordered cubic scalar counter](./cubic-scalar-count.md). Let \(T\) be the number of distinct candidate and challenge addresses and let \(C\) count those addresses with first-pass colour one. Its final supplied colour is zero, so \(C<T\). Both passes use the same two spatially quadratic transport letters with the original affine phase bit. The pass bit complements the fresh cubic colour in the second pass. Take the compact work interval \([2m,3m)\) with \(m\ge4T\).

For \(u\) in range write \(E(u)=2(2m+2u)\) for the raw state with even work and scratch zero. The first pass sends \(E(v)\) to \(E(v+C)\). The midpoint scratch is zero by the last supplied colour. The complementary pass, started at \(E(u)\), finishes at the raw state
\[
Y(u)=2\bigl(2m+2u+2(T-C)-1\bigr)+1.
\]
The subtracted one is the final supplied one omitted by the one-packet delay. The final raw scratch is one. These formulas apply as long as the live work stays in the compact interval. In particular, the full product on a canonical start \(E(v)\) finishes at
\[
B(v)=Y(v+C)=2\bigl(2m+2(v+T)-1\bigr)+1.
\]
This constant is computable from \(v,m,T\) without the count.

## A single \(\mathsf{PP}\) query with an initial interval

Fix a threshold \(0\le K\le T\), set \(U=T-K\), and allow the raw initial segment \([0,E(U)]\). Forbid terminal states strictly above \(B(U)\). The largest allowed start goes to \(B(U)\), so numerical order guarantees safety for every allowed start, including raw starts outside the compact codes. The state and layer of the query are fixed at \(E(T)\) and the end of the first pass.

If \(C\ge K\), take the allowed start \(E(T-C)\). Its index lies between zero and \(U\), and the first pass sends it exactly to the probe. Forward closure forces a one. The existence of this start is a proof of the label. Computing its address is unnecessary for constructing the graph or querying the probe.

If \(C<K\), the probe goes to \(Y(T)>B(U)\), since the terminal work exceeds the bound by \(2(K-C)\). It is therefore forced to zero by the taboo suffix. At the largest start and on the probe suffix all live compact residuals stay at most \(4T-1<m\). This follows from monotonicity of the in-range packet increments and the displayed endpoint allowances, so the packet bound holds even if the largest midpoint index exceeds \(T\). The exact same bound covers the witnessing start in the positive case.

For \(\mathsf{PP}\)-hardness, let \(S\) count accepting witnesses of a polynomial-time Boolean verifier with \(w\ge1\) witness bits, and ask \(S\ge t\), where \(t=2^{w-1}+1\) is the strict majority threshold. Supply the complementary verifier to the counter, so the number of passing proposed gate traces is \(2^w-S\). If the candidate field has length \(b\) and the number of local gate checks is \(h\), the count is \(C=2^h(2^b-2^w+S)\). Choose the public \(K=2^h(2^b-2^w+t)\). This is the usual majority-witness definition of \(\mathsf{PP}\). [Threshold-count definitions](https://mathcs.clarku.edu/~fgreen/papers/cep.pdf#page=5)

One graph per input length also follows with the external input in an unchanged leading state field, as in the scalar count construction. Use the same local initial and terminal comparators in each lane. The gate-trace equations in the external bits, witness and trace stay quadratic, hence their challenge colour stays jointly cubic. All lanes are ordered and independent. The probe concatenates the raw input bits with the fixed local state address and uses a fixed midpoint layer. In this succinct predicate model, a universal polynomial bound on ordinary cut size already implies \(\mathsf{PP}\subseteq\mathsf{P/poly}\) by one probe substitution. A uniform polynomial-time evaluator of one coherent cut would give \(\mathsf P=\mathsf{PP}\).

## A singleton start for exact count equality

Start only at \(E(0)\), and forbid **every** terminal raw state other than \(B(0)\). The intended start always reaches this one allowed state. Use the same midpoint layer, with probe \(E(K)\).

If \(C=K\), the start reaches the probe. If \(C\ne K\), the probe finishes at \(Y(K)\ne B(0)\), so its own suffix forces a zero. This excludes counts on **both** sides of \(K\). The taboo predicate is explicitly the negation of equality with the single allowed raw state, including the lowest scratch bit. No terminal comparison depending on the unknown count is used.

For \(\mathsf C_{=}\mathsf P\)-hardness, compare two \(\#\mathsf P\) verifier counts on a common witness length \(w\). Pad with fixed bits to preserve counts if needed. A verifier with a fresh choice bit evaluates the first verifier when the bit is zero and the negation of the second when the bit is one. Its number of accepting witnesses is \(2^w+S_1-S_2\). Equality of the two counts is equality of that number to \(2^w\). Supply this verifier to the scalar counter and compute the corresponding failing-trace colour count \(K=2^h(2^b-2^w)\). [Definition of exact counting classes](https://mathcs.clarku.edu/~fgreen/papers/cep.pdf#page=5)

Both constructions use succinct endpoint predicates. The transition degree does not charge the independent initial and terminal comparators. This is the same acceptance-set convention as in the [ordered shift readout](./ordered-shift-shared-cut.md), whose degree guarantee concerns a different transition description. Here no additional transition or clock phase is introduced.

Lean checks both forcing implications from the packet endpoint identities, the start and taboo inequalities, and the in-range bounds. The replay runs the actual arithmetic letters, including the delayed bit, for all tested colour tapes and thresholds. The compiler supplies all clock bits and endpoint tests without evaluating the count. [Lean](./CountForcedProbe.lean) · [Axiom audit](./count-forced-probe-audit.log) · [Replay](./check-count-forced-probes.py) · [Replay output](./count-forced-probe-replay.log)
