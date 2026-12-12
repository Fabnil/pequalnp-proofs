# Formula size of cuts on dense five-state graphs

Consider the succinct safe graphs of [Shared dense graphs and compact verifiers](ordered-dense-compact.md). The transition word uses two nonidentity monotone maps on five states, the clock is binary and a circuit evaluates the letter at an index. The polynomial-size De Morgan formula bound for coherent cuts in this model is equivalent to \(\mathsf{NP}\subseteq\) nonuniform \(\mathsf{NC}^1\). A projected SAT instance gives the lower transfer. The upper transfer handles the adaptive oracle computation of cut labels.

## Quantitative transfer by literal projections

Write \(F_{\mathsf{SAT}}(q)\) for the maximum minimum De Morgan formula size of SAT over input lengths at most \(q\), in a padded 3-CNF encoding with variable indices and literal signs. Fix a safe graph \(G\) of description length \(n\). The known one-index bound supplies a graph-specific cutoff \(h\) of at most \(O(n)\) bits and a polynomial-time SAT-oracle machine for a valid cut with this cutoff hardwired. For some fixed polynomial \(p\), all its queries have length at most \(p(n)\), including the number of clock and state input bits in the graph description length. Unroll the computation as a Boolean circuit, giving each SAT call the appropriate formula as a circuit. Length selection and query formation have polynomial overhead. This gives a circuit of size at most
\[
S=p(n)\bigl(1+F_{\mathsf{SAT}}(p(n))\bigr),
\]
after increasing the fixed polynomial \(p\) if needed. Adaptive queries can make this circuit deep.

Instead use a Tseitin encoding of that circuit with its output constrained to one. Keep all clauses and variable indices fixed except the signs of unit clauses fixing the input address bits. The resulting 3-CNF is satisfiable exactly when the circuit's output is one. It is a literal projection of the address into a SAT instance of length \(O(S\log(S+2))\). Substituting literals or constants in a SAT formula of that length gives a cut formula of size at most \(F_{\mathsf{SAT}}(O(S\log(S+2)))\). The same projection transfers a SAT formula's depth at that length. It avoids composing logarithmic-depth circuits sequentially along the oracle transcript.

In the other direction, dense four-state graphs have a uniform shared SAT replay with one forced probe per input. Each address is a concatenation of the SAT input with fixed fields. Restricting any cut formula to this literal projection gives a formula for SAT at the original input length, preserving its depth and weakly decreasing its size. The width-four graphs embed in width five while preserving the cut labels. [Dense four-state replay and its address field](ordered-dense-rank.md)

Thus polynomial-size SAT formulas suffice for every graph and are required by the shared family. The characterization concerns De Morgan formulas or bounded-fanin logarithmic depth. The ordinary circuit-size characterization uses \(\mathsf{P/poly}\). Separating polynomial formula size on these cut graphs is equivalent to separating \(\mathsf{NP}\) from nonuniform \(\mathsf{NC}^1\).

## Nearly cubic formula lower bounds for two saturated shifts

Andreev's function on \(n\) bits has a linear-size bounded-fanin circuit. Compute parities on the disjoint groups of the second half of the input, then use the parities to select an entry from the truth-table field in the first half. A binary multiplexer tree uses a linear number of gates. Yet the function requires \(n^{3-o(1)}\) De Morgan leaves by Håstad's formula lower bound. [Håstad, *The Shrinkage Exponent of De Morgan Formulæ Is 2*, Thm. 8.1](https://johanhastad.se/shrinkgeneral.pdf#page=16)

Use the five-state \(\mathsf{coUP}\) replay over the two saturated unit shifts. On address input \(x\), the verifier accepts a gate trace exactly when every local gate equation holds and the output is zero. There is at most one accepting trace, with \(O(n)\) bits, and it exists precisely on a negative input to Andreev's function. The gate equations and output test give an \(\mathsf{AC}^0\) verifier. The replay has singleton start 2, forbidden top 4 and final product image \(\{3,4\}\). Its probe has state 2 and a layer whose varying field is exactly \(x\). If the verifier accepts no trace, the start reaches that probe. If it accepts one, the probe reaches state 4. Each cut therefore computes Andreev's function on the probe projection. [Five-state \(\mathsf{coUP}\) replay and Lean checks](ordered-shift-five-states.md)

The letter evaluator is \(\mathsf{AC}^0\), using the gate-equation verifier and the replay's fixed-offset clock decoding. The graph description has polynomial bit length, and a layer address has \(O(n)\) bits. These explicit graphs force \(n^{3-o(1)}\) formula size and at least \((3-o(1))\log_2 n\) depth for every cut, or equivalently the same lower bounds in terms of the order of the layer-address bit length.

## Uniform synthesis

A candidate cut formula is verified by universally checking vertex bounds, the endpoint conditions and one transition at an input layer and state. Its evaluation there is deterministic polynomial time in the description and formula size. With a polynomial formula bound, guessing a formula or searching its description bit by bit is therefore in \(\mathsf{FP}^{\Sigma_2^{\mathsf P}}\).

Uniform polynomial-time synthesis of polynomial-size formulas is equivalent to \(\mathsf P=\mathsf{NP}\) together with \(\mathsf{NP}\subseteq\) nonuniform \(\mathsf{NC}^1\). Necessity follows by synthesizing a cut of the shared SAT family and reading the probe, as well as by the nonuniform size implication. For sufficiency use the preceding synthesis search under \(\mathsf P=\mathsf{NP}\). Uniform \(\mathsf{FP}^{\mathsf{NP}}\) synthesis is equivalent to \(\mathsf{PH}=\Delta_2^{\mathsf P}\) together with the same formula-size inclusion. For necessity use the supplied-instance \(\Sigma_2^{\mathsf P}\)-hard forced probe. For sufficiency the assumed collapse carries out the formula search in \(\mathsf{FP}^{\mathsf{NP}}\). [Supplied-instance hardness](ordered-dense-threshold.md)

These are mathematical reductions using the existing verified width-four replay and width-five transition classification. The reductions themselves have not been formalized in Lean.
