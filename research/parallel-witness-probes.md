# Parallel witness extraction from defect-one coherent cuts

Let a verifier \(V(x,y)\) have at most one accepting \(q\)-bit witness for each \(n\)-bit \(x\). The verifier is public. The value of \(x\) is part of a query to a single shared graph for each length. Use \(U,D\) for the saturated unit shifts on \(0,1,2,3\) and allow identity. Require the singleton start \(1\), and forbid state \(3\) at the end.

**Theorem.** There is a shared graph with full product exactly \(U\). If a coherent cut on this graph has \(g\) gates, the existence flag and the \(q\) witness bits (zero on no instances) can be computed with \((q+1)g+2\) gates. For total relations the bound is \(qg+2\). The copies of the cut are queried in parallel by literal address substitutions. A circuit for the existence flag and witness gives a coherent cut with only \(O(q)\) extra gates. The decoder uses one evaluation of \(V\) at the candidate's address, regardless of whether the candidate is the witness.

## A public block for each mask

Index blocks lexicographically by \((x,A,b)\), where \(A\in\{0,1\}^q\) is a mask and \(b\) is a flag. In the block use the guard
\[
 V_{A,b}(x,y)=V(x,y)\ \land\ 
 \bigl(b\ \lor\ \textstyle\bigvee_{j=1}^q(A_j\land y_j)\bigr).
\]
This is still unambiguous for every mask, including encodings with several chosen indices. Use one \(2^q\)-slot prefix with \(U\) at the accepting candidate and identity elsewhere, then one \(2^q\)-slot suffix with \(D\) at the same candidate and identity elsewhere. Append a final \(U\) to the whole graph. Its length is \(2^{n+2q+2}+1\). A decoder gets a block and a witness candidate simply by splitting the binary address.

Each complete block is identity or the upper cap \(D\circ U=\min(\,\cdot\,,2)\), so it fixes \(1,2\). The final up shift absorbs any such cap, leaving the full product \(U\) of absolute defect one. The actual trajectory always enters and exits each block at \(1\), finishing at \(2\), which is safe. At the midpoint, state \(2\) is reached if the guard accepts any candidate. Otherwise its suffix is identity, all later blocks fix it, and the final up shift sends it to the forbidden top. Hence every coherent cut gives the same answer there.

For bit \(j\), choose the public mask having just coordinate \(j\) set and take \(b=0\). To read existence, take \(b=1\). The midpoint address consists of the input bits \(x\), the mask and flag constants, the suffix phase bit, the all-zero candidate, and the constant state. Thus \(q\) copies and, when needed, one existence copy of the cut suffice, sharing a pair of constants. No output of any copy controls the address of another.

Conversely evaluate the witness \(y^*(x)\), setting it to zero when absent, and its presence flag. The same mask guard on these wires decides whether the current block contains an accepting slot. If so, state \(2\) is reached after that slot in the prefix and until that slot in the suffix. The order test of the candidate address versus \(y^*(x)\) costs \(O(q)\) gates. Taking the downset of the actual reachable singleton at each time gives the cut, including the final up step. [Comparator and rank lemmas for the unmasked clock](shared-witness-cut-cost.md)

## Consequences for unrestricted circuits and for an oracle decoder

For a polynomial-time permutation \(\pi\), use \(V(x,y)=[\pi(y)=x]\). All unmasked decision probes are one. The masked probes give the inverse bits, so polynomial-size coherent cuts on this family are equivalent to polynomial-size inversion circuits. If the forward verifier is expressed as a CNF with a unique auxiliary gate transcript, the [one-negation decoder](shallow-defect-one-cuts.md) applies and the original witness coordinates can still be selected individually. A lower bound on inversion of a particular permutation transfers to every coherent cut, even with four states and defect one.

For any explicit verifier in this class, solving witness-prefix existence in NP suffices to construct the witness circuit by \(q\) lexicographic choices. In particular, \(\mathrm{NP}\subseteq\mathrm{P/poly}\) supplies polynomial-size cuts for every family in this construction with polynomial-size verifier and polynomial witness length. A superpolynomial unrestricted cut lower bound for such a family would imply \(\mathrm{NP}\not\subseteq\mathrm{P/poly}\).

For uniformly polynomial-time unambiguous verifiers, the exact small-cut question for this class is \(\mathrm{UP}\subseteq\mathrm{P/poly}\). A cut of polynomial size gives the existence flag by one literal projection. Conversely the witness-prefix existence language for a fixed unambiguous verifier belongs to UP because fixing a prefix leaves at most one accepting continuation. Polynomial-size circuits for that language can be used \(q\) times to extract the witness, giving the upper bound above. The polynomial bounds here are allowed to depend on the verifier.

There is a separate unconditional bound when the forward permutation is a black box and an evaluator has to work for all permutations. To read the first inverse bit of a fixed target \(x\), fewer than \(2^{n-1}\) deterministic forward queries can all be answered by distinct values other than \(x\). Both domain halves still contain an unqueried point, and one can complete the partial permutation with the preimage in either half. For a uniform random permutation, after \(Q\) distinct forward queries the target is found with probability \(Q/2^n\). Conditional on failure, its preimage is uniform over unqueried points. Thus the success probability for the bit is at most \(1/2+Q/2^n\). Error at most one third requires \(Q\ge2^n/6\). Each decoder query in the masked graph needs at most one forward-permutation query, so the same lower bound applies to evaluation of the corresponding forced bit by oracle access to the decoder. This is a query lower bound with the graph specified through an oracle.
