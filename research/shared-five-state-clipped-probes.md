# One five-state clock forcing all fixed-verifier queries

Let \(\Phi(X,Y)\) be a fixed 3-CNF with \(m\ge1\) clauses, input field \(X\), and existential field \(Y\). There is one safe graph with a five-state numerical chain, a binary layer address, an affine clock profile of \(O(\sqrt m)\) bits and one jointly quadratic clock bit. A polynomial-time probe map \(X\mapsto (t_X,s_X)\) forces the value of \(\exists Y\,\Phi(X,Y)\) in every coherent cut of this graph. The description and construction time are \(2^{O(\sqrt m)}\operatorname{poly}(m+|X|+|Y|)\). The permitted decoder is a table of ordered maps on the profile and bit. Its letters have rank at most four.

## Make the assignment constraints joint in the query and scan

Use the [clipped selector](clipped-motif-eth-bound.md). Partition the clauses into \(g=\lceil\sqrt m\rceil\) groups, tabulate all local satisfying assignments, and pad the lists by duplicates. If a list is empty, a constant rejecting graph suffices. Before the unary choices have been enforced by the clock, agreement of common variables has the form of an affine system in the selector vector \(\chi\). Include equalities identifying every occurring input variable with its corresponding coordinate of \(X\). Thus the complete affine system is
\[
A\chi=BX+c .
\]
The clock will impose the remaining requirements that each group make a single choice.

Gaussian elimination describes the affine set \(E\) of \(X\) for which the system is feasible. Fix a linear extension of a right inverse for \(A\) on its image and a basis matrix \(K\) for \(\ker A\). Let \(\chi_0(X)\) be the resulting affine particular-solution expression. For \(X\in E\), the map \(a\mapsto\chi_0(X)+Ka\) covers exactly the feasible selector vectors. Use that expression for every \(X\), including inputs outside \(E\). The construction of the clock uses only the fixed formula and does not receive the eventual query. The probe can test membership in \(E\) by an affine system. Every \(X\notin E\) has answer zero.

Insert the symbolic expression for \(\chi\) into the one-bit clock from the [four-state scanner](width-four-eth.md). Its coefficient on each scan bit is affine in \((X,a)\). Therefore the scalar clock remains jointly quadratic in the layer address. The profile and its lookup table do not depend on the particular query \(X\). For each \(X\), the complete scanner word \(P_X\) fixes the largest working state \(3\) and sends \(0\) to \(3\) exactly on a successful selector. On \(E\) this is equivalent to \(\exists Y\,\Phi(X,Y)\).

## Preserve a negative answer through later input blocks

Use working states \(0,1,2,3\) and a greatest forbidden state \(4\). Every scanner letter fixes \(4\). In the block selected by the most significant field \(X\), run \(P_X\), then its conjugate \(rP_X r\) under \(r(i)=3-i\) on the working states. Finally use the ordered idempotent router
\[
(0,1,2,3,4)\longmapsto(0,0,0,4,4).
\]
Use one outer section bit to assign the router the second half of the input block, and use one reflection bit to select the two words in the first half. Repeating the router fills the remaining addresses. The total transition address has a binary length equal to the sum of these field lengths. Conjugated working maps are nondecreasing and extending them by the greatest fixed state preserves order.

Start at \(0\). After the first scan the true state is either \(0\) or \(3\). In the former case the reflected word fixes \(0\); in the latter it takes \(3\) back to \(0\). The router fixes \(0\). Thus every true input block starts and ends at \(0\), including the blocks outside \(E\). The graph is safe.

For \(X\in E\), let the probe be state \(3\) at the start of the reflected word of that block. If the verifier accepts \(X\), the common true path visits the probe. If it rejects \(X\), the reflected word fixes its hypothetical starting state \(3\), then the router sends it to \(4\). No later block can leave \(4\). Every coherent cut therefore has the specified bit. For \(X\notin E\), use state \(4\) at the same layer. That probe necessarily has label zero. This yields a single graph and a polynomial-time probe function for all inputs of the verifier, even when its affine relaxation has infeasible input fibres.

The construction uses a subexponential-size verifier representation after the chunk expansion. The [polynomial-size one-channel shared scanner](quadratic-carry-scan-hardness.md#one-graph-per-input-length) uses six states and a different verification method. Here the clipped selector removes a working state. The shared forced labels above do not by themselves imply a lower bound against circuits of size polynomial in the expanded graph description.

Lean checks that the local route preserves the common true start and sends an unsuccessful probe to the greatest fixed state. The clock and verifier reductions are textual. [Lean](PackedQueryRouter.lean) · [Axiom audit](packed-query-router-audit.log)
