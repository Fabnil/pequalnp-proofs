# Witness search from indexed coherent cuts

The [four-state ordered construction](ordered-indexed-cut.md) encodes an arbitrary verifier \(V(x,y)\), where \(x\) has \(n\) bits and \(y\) has \(p\) bits. Every indexed coherent cut for that graph gives a witness selector for \(V\). Conversely, a witness selector gives a coherent cut of polynomially related size. A selector is required to return an accepting witness on inputs that have one. Its behavior on the other inputs is unrestricted.

Let \(g\) be the gate budget of a cut circuit and \(s\) the gate budget of a multi-output selector circuit. The forward selector costs at most \(pg+2\) gates. With the witness-existence bit as an additional output it costs at most \((p+1)g+2\) gates. If \(V\) takes \(v\) gates, the reverse cut construction costs \(s+v+O(p+1)\) gates. These bounds count fan-in-two AND and OR gates, unary NOT gates, and two shareable constant gates. Input arities are explicit. Both constructions on gate lists are uniform in the circuit and the indicated wiring of the graph.

## Extracting a witness by bisection

Write \(W=2^p\). The ordered block for \(x\) starts with a normalization and a first scan of the witnesses. It then exposes the probe and begins its second scan. Within the second scan, update \(U=(0,0,2,3)\) is applied when \(V(x,y)=1\). Every other update in this scan is the identity. Immediately after the \(W\) witness positions comes \(Z=(0,2,2,2)\), followed by identity padding. Let \(b_x(j)\) be the cut value at state 1 and scan position \(j\), where \(0\le j\le W\) and \(j=W\) is just before \(Z\).

For an input with a witness, the ordered construction forces \(b_x(0)=1\). At the end of the scan, \(Z\) maps state 1 to state 2. Every subsequent complete block keeps state 2 in the forbidden high class, so cut coherence forces \(b_x(W)=0\). If \(b_x(j)=1\) and \(b_x(j+1)=0\), the update at \(j\) cannot be the identity. Consequently \(V(x,j)=1\), with \(j\) encoded as a \(p\)-bit witness.

Maintain a dyadic interval whose left endpoint has cut value 1 and whose right endpoint has value 0. One midpoint evaluation determines which half preserves this invariant. Keep the upper half when the midpoint value is 1, and the lower half otherwise. After \(p\) iterations the interval has length one and its left endpoint is the required witness. The argument permits arbitrary fluctuations of the cut at other positions. On a negative input the algorithm still produces a word, and no word satisfies the verifier.

Each midpoint address is a prefix of the already selected bits, then one, then enough zero bits to complete the address. The circuit output on that address is the next selected bit. In the original graph encoding the current block bits are precisely \(x\). The second-half bit, state bits, and the remaining address bits in each query are constants or wires from previous copies of the cut circuit. Even the special endpoint at \(j=W\) need not be evaluated to construct the selector. Thus \(p\) copies of the cut circuit and two shared constants suffice. A further copy at \(j=0\) supplies the witness-existence output, using the same constants. [Bisection and shared-wire gate bound in Lean](CutWitnessSearch.lean) · [Witness selector for the ordered cut](OrderedWitnessCut.lean)

## Building a cut from any selector

Let \(u(x)\) be the selected witness word and put \(H(x)=V(x,u(x))\). By the selector guarantee, \(H\) is the witness-existence bit. Represent time in the same block and position coordinates as in the ordered construction.

- At the entrance of a block, accept states 0 and 1. After its normalization and throughout the first scan and probe, accept state 0 and also state 1 exactly when \(H(x)=1\). The normalization maps both accepted states to 0. On a negative input the first scan is all identities, and the probe map fixes 0. On a positive input all the first-half maps after normalization preserve the set \(\{0,1\}\).
- Before applying the exit update \(Z\), accept state 0 throughout the second scan. Accept state 1 exactly when \(H(x)=1\) and the current position in the scan satisfies \(j\le\mathrm{value}(u(x))\). If this label changes from 1 to 0, the edge is at the selected witness. That update is \(U\), sending state 1 to state 0. When the label stays 1 both \(U\) and identity preserve the accepted set. When it stays 0 both maps fix state 0.
- At the exit only state 0 is accepted immediately before \(Z\). It maps to 0. After \(Z\), accept both low states through the padding, the next block entrance, or the final layer. The endpoints meet the complementary high-bit conditions.

The formula uses one shared selector output word and one verifier test at that word. A binary comparison, the half and boundary tests, and the constant-width state test cost \(O(p+1)\) gates. The data bits are wires from the block address. This proves the stated reverse bound. [Coherence for the selector-guided finite trace in Lean](OrderedCutFromWitness.lean)

## Total relations and testing coherence

For a polynomial-time computable permutation \(P_n\) of the \(n\)-bit words, take \(V(x,y)=[P_n(y)=x]\). Every input has exactly one witness. The probe label is identically one, while any circuit for the full cut computes \(P_n^{-1}\) by the bisection above. Conversely an inverter gives a cut. Thus even a family with constant probe labels and a guaranteed satisfying continuation can have the full complexity of inverting a permutation, assuming the corresponding hardness of inversion. Under \(P=NP\), a polynomial-time selector can be obtained by querying witness existence after fixing one more witness bit at each step.

## One witness forces comparison at every scan position

When there is exactly one witness \(u(x)\), the two scan endpoints and coherence force
\[
 b_x(j)=1[j\le \mathrm{value}(u(x))]\qquad (0\le j\le W).
\]
Indeed, at every unwitnessed position the identity update forbids a drop. Before the unique witness the label must therefore stay one from the entrance. After the witness every transition through the scan finish is also identity, so the label must already be zero. In particular one query at \(j=2^{p-1}\) gives the most significant witness bit, for \(p\ge1\). This restriction preserves AND/OR depth and the number of NOT gates. [Forced comparison in Lean](OrderedWitnessCut.lean)

If there is no witness, identity throughout the second scan and the false value at its end force every scan label to zero. Thus for any relation with at most one witness per input, the scan exactly computes the predicate
\[
 T(x,j)=[\exists y\, (V(x,y)\land j\le\mathrm{value}(y))]
\]
on \(p\)-bit addresses \(j<W\). Fixing the other time and state ports gives a circuit for \(T\) of size at most \(g+2\). Conversely, a single evaluation of \(T\) suffices to implement the cut. Use \(j=0\) in the first half to obtain the probe value and the actual second-scan address in the second half. A mask on each of the \(p\) address bits performs this selection. Outside the scan and first half, use the same fixed entrance and exit labels as before. At the address \(j=W\) immediately preceding \(Z\), force the state-1 label to zero. The overhead is \(O(p+1)\) gates.

For an explicit family, let \(p=n\) and use the permutation
\[
 P_n(y)_i=y_i\oplus y_{i+1}\quad (i<n),\qquad P_n(y)_n=y_n.
\]
Its inverse has most significant bit \(y_1=\bigoplus_{i=1}^n x_i\). The verifier \(P_n(y)=x\) is a linear-size width-three CNF, because each residual equation involves at most three variables. Conditionally selecting the ordered update from this verifier uses polynomial-size constant-depth circuits. In particular one can pad the first half with identity updates so that its \(2^n\) witness queries occupy a whole binary-aligned band. Then the witness bits are read directly in either half, and decoding the block phases takes a constant number of bit strings and fixed zero or one tests. Every cut has a restriction computing parity at the fixed within-block scan position \(2^{n-1}\). For AND/OR depth \(d\ge2\), even with unbounded fan-in and input negations, Håstad's parity lower bound gives \(\exp(\Omega_d(n^{1/(d-1)}))\) gates. [Håstad, Almost Optimal Lower Bounds for Small Depth Circuits](https://johanhastad.se/largesmalldepth.pdf)

More generally, start with an ordinary circuit on \(m\) data bits with \(s\) fan-in-two gates. Name all gate values, with the designated output last in topological order. A triangular permutation on the \(m+s\) named bits replaces each gate value by its XOR with the evaluation of that gate on the named predecessor values and leaves data bits unchanged. Its inverse reconstructs all values in topological order. The verifier for this permutation is a linear-size width-four CNF with \(O(1)\) variables per residual equation. Arrange the designated output as the most significant witness bit. Pin the \(s\) residual input bits to zero and query the same fixed scan comparison. The restricted cut then computes the original circuit's output, with the \(m\) data bits passed by wire. This gives a single-query projection for known restricted-model lower bounds, without the sequential depth cost of bisection.

## Local defects and oracle access

A local certificate also follows from bisection. Suppose a candidate circuit gives the correct values 1 and 0 at the two scan endpoints of a positive block. If the extracted witness fails verification, the found descending position is an explicit violated identity edge at state 1. On the other hand, a simple circuit can pretend every selected witness is the all-zero word when the relation is total. It then has at most one violating position per block, even when arbitrary witnesses cannot be computed by small circuits. For the false selected witness the transition there is the identity. Its density among second-scan positions is at most \(2^{-p}\).

In the truth-table oracle model, even recovering an oracle-free circuit for any valid cut of a promised permutation relation requires \(\Omega(N^2)\) verifier queries for \(N=2^n\) possible inputs and \(N\) possible witnesses. Each valid cut determines the entire permutation by extraction. To see the bounded-error lower bound, fix the algorithm's random coins, omit repeated queries and bound its decision tree depth by \(q\). Each transcript contains at most \(N\) yes answers, so there are at most \(\sum_{i\le N}\binom qi\) transcripts. Each successful leaf identifies at most one permutation. On a uniform random permutation, a randomized algorithm with success at least \(2/3\) has a fixing of its coins successful on at least \(2N!/3\) permutations. For \(q\ge N\), the transcript count is at most \((eq/N)^N\), whereas \(N!\ge (N/e)^N\). For \(q<N\), the count is at most \(2^q\), already too small for large \(N\).

A deterministic exact solver needs at least \(N(N-1)/2\) verifier queries in the worst case. An adversary answers zero whenever some compatible permutation avoids the queried cell. Otherwise that cell is already forced. The remaining compatible permutations are the perfect matchings of the bipartite graph of cells not eliminated by zero answers. A graph with a unique perfect matching has at most \(N(N+1)/2\) edges. Identify each matched pair and orient each unmatched edge from its left pair to its right pair. A directed cycle among the resulting vertices would give an alternative perfect matching, so the graph of unmatched edges is acyclic and has at most \(N(N-1)/2\) edges. This bounds the number of eliminated cells needed before the solver can return a cut. These query bounds allow unlimited gate-list computation and concern truth-table access.
