# From structural certificates to sparse pinned covers

Fix a CNF \(F\) with \(v=a+p\) variables, \(a\) pinned coordinates, \(p\) free variables, \(m\) indexed clauses and \(\ell\) literal occurrences. The description lists the variable indices and signs of the literals. Its bit length is polynomial in \(v+m+\ell+1\), including the pin set and the chosen order of free variables. Write \(V(X,Y)\) for satisfaction by pins \(X\) and free word \(Y\). Each ordered free word can be interpreted as a \(p\)-bit integer, with the first bit most significant.

For graphs whose edges constrain XORs of adjacent witness bits, the ordered cut admits an exact \(\mathsf{AC}^0\) criterion in terms of a short cycle basis and distances to already scanned vertices. The open grid has shallow cuts even when both residual width certificates below are exponential and every shallow cover selector needs superpolynomial size. [Graphical XOR criterion and examples](signed-graph-witness-cuts.md)

## The missing circuit

`SparsePinnedTriples.sparse_reduction` fixes a board of \(7v+6\ell+m\) vertices and at most \(6(v+\ell)\) triples. For each fixed \(X,Y\) satisfying \(V\), there is one covering list of size \(2(v+\ell)\). The gate transfer starts with a circuit computing one satisfying extension on every input. `SparsePromiseTransfer` restricts this requirement to a specified set of feasible inputs. Either version adds at most \(6(v+\ell)\) gates for flags of the triples, and reads an assignment bit directly from a designated flag. Raw pin wires, constant wires in this board model, and multiple taps into one wire carry no additional gate charge. The explicit board can be generated from the variables and occurrences. [Sparse pinned reduction](SparsePinnedTriples.lean) · [Promise transfer and readout](SparsePromiseTransfer.lean)

`OrderedWitnessCut.cmp_witness_of_ordered_cuts` begins with a single circuit computing the state-1 clear-scan label on each pair \((X,J)\), where \(J\) is an addressed trial witness. The labels must belong to a coherent cut for the ordered blocks with verifier \(V\). Its fixed wiring map reads pins, trial bits and shared constants. Bisection needs at most \(p\) copies of the circuit and two shared constant gates, for a budget \(pg+2\) if the query has budget \(g\). The theorem checks the returned word whenever there is a passing trial, even for a cut with nonmonotone labels. The lists of trials are used to state the cut conditions. They are not inputs to the gate circuit. [Ordered extraction](OrderedWitnessCut.lean)

The first missing step is a small, shared circuit for these labels. A decision bit for \(\exists Y\,V(X,Y)\) determines only the first clear label. A circuit already outputting a witness can supply the remaining labels by comparison, so that reverse construction uses the proposed conclusion. There is a canonical alternative
\[
  T(X,J)=[\exists Y\ge J\; V(X,Y)].
\]
Its only true-to-false drop is at the largest accepted word. `OrderedTailCut.scheduleCut_valid` constructs the corresponding coherent cut across the blocks without choosing any word. `clearLayer_le_tail` also proves that any coherent cut is bounded above by this suffix predicate on the clear column. A unique passing word forces equality there. [Canonical tail cut](OrderedTailCut.lean) · [Forced column for a unique witness](OrderedWitnessCut.lean)

**Finite bridge.** If a \(g\)-gate query computes \(T\) by the fixed wiring map, then `sparseListOn_of_ordered_tail` constructs a single cover circuit on the inputs having an extension. Its gate budget is
\[
  pg+2+6(v+\ell).
\]
The more general `sparseListOn_of_ordered_cut` accepts any shared coherent-cut query. Both results quantify over all pin words and use aliases to restore the pinned output coordinates without additional gates. Either theorem applies when some inputs have no satisfying extension. The conclusion on the entire domain follows when every pin word has one. [Lean bridge](OrderedSparseWitnessBridge.lean)

## Two structural certificates

The first certificate consists of an order of free variables and a bound \(W\) on the number of different hit sets at a prefix. A hit set records which clauses crossing the prefix boundary were already satisfied by some processed free literal. States truncate past clauses and keep the pins symbolic. When a clause leaves the boundary unsatisfied by its free variables, the edge requires the OR of its pinned literals. With \(\ell_X\) pinned occurrences, the exact tail circuit has the budget
\[
  g\le a+\ell_X+2Wm+9Wp+p+3
\]
in the binary AND, OR and unary NOT basis. Two backward bits per state record unconstrained feasibility and lexicographically constrained feasibility. A forward one-hot pass through the feasibility wires selects a witness directly within \(O(a+\ell_X+W(m+p))\) gates. This direct construction reuses the guarded graph. The general \(pg+2\) extraction remains available for a cut given only as a circuit. The state enumeration verifies the width bound from the ordered formula alone. A failed bound rejects as soon as it finds a layer with \(W+1\) distinct states. Neither the enumeration nor the circuit loops over pinned words. [Compiler and gate counts](symbolic-witness-frontier.md)

The second certificate is a subcubic branch decomposition with residual PS-width \(k\), calculated on the variables and clauses after deleting the pinned occurrences. Hit-set messages on both orientations of each tree edge verify the bound by unions and projections. Introduce a private proxy for the pinned portion of each clause. Adding its leaf next to that clause preserves width up to \(\max(2,k)\). The published d-DNNF compiler applied to the proxy formula gives size \(s=O(\max(2,k)^3(p+m))\). Substituting pin ORs is done only after compilation. On a fixed pin word, bottom-up feasibility and top-down binary choices select a satisfying trace with \(O(s)\) gates. The AND nodes have disjoint free-variable supports, so all selected literals are consistent even with shared subcircuits. An ordinary comparison with this selected word supplies a coherent query in any prescribed witness order at cost \(O(a+\ell_X+m+s+p)\). To obtain the exact tail one can compute a lexicographically maximal vector at every d-DNNF gate instead, with cost \(O(a+\ell_X+m+ps+p)\). Both algorithms are uniform given the stated certificate. They use a known structural compiler and derive the symbolically pinned witness and cut bounds from it. [Branch compiler and verification](symbolic-witness-frontier.md) · [Bova, Capelli, Mengel and Slivovsky, Theorem 1](https://florent.capelli.me/publi/cnf-to-ddnnf-upper-bound.pdf)

For example, impose \(u_i=r_i\) and \(v_i=u_i\oplus x_i\) in \(n\) independent components with pinned \(r_i,x_i\). There are \(O(n)\) clauses and occurrences and precisely one witness for each pin word. A branch decomposition grouping the components has PS-width at most four. The order placing every \(u_i\) before every \(v_i\) has \(2^n\) distinct hit sets at its midpoint, since the open XOR clauses distinguish all assignments to the \(u_i\). The branch certificate nevertheless gives a linear-gate ordinary cut and cover selector for this prescribed order. A third example in the compiler note has width three in the prefix construction and unbounded residual incidence treewidth. Its clauses have unbounded length. For residual 3-CNF the same note proves that a layer with \(u\) earlier variables incident to crossing clauses has at least \(2^{u/2}\) different hit sets. [Examples and width limitation](symbolic-witness-frontier.md)

The width parameters describe the gate network built from a known decomposition. Sæther, Telle and Vatshelle count precisely satisfiable clause sets in branch decompositions, including the linear case used for the first certificate. Bova and Slivovsky merge prefixes yielding identical residual functions to obtain OBDDs. Here the input pins may be shared across arbitrarily many clauses. Keeping them as symbolic edge conditions avoids merging entire functions of the pin word. For example, \(\bigwedge_i(x_i\lor y_i)\) has one hit set per layer if all \(y_i\) are processed first, while an OBDD in that combined order has \(2^p\) distinct residual functions just before the pins. An interleaved OBDD order can avoid that blowup. [PS-width](https://arxiv.org/abs/1402.6485) · [OBDD compilation](https://arxiv.org/abs/1411.5494)

## Depth separation on one sparse formula

In a triangular specification \(w_i=f_i(X,w_{<i})\), compare the trial word to its local equations in their dependency order. Before the first failed check, induction shows that all tested witness bits agree with the unique solution. At the failed check, trial bit zero means the trial word is smaller. Hence \(T\) is an OR of first-failure tests plus the all-checked case. Bounded-depth local checks give a bounded-depth cut even when evaluating the witness by the recurrence is sequential. [First-failure equality in Lean](TriangularWitnessTail.lean)

Take the width-three linear CNF expressing \(w_i=w_{i-1}\oplus x_i\), with \(w_0=0\). It has one witness on each pin word. The forward order gives a polynomial \(\mathsf{AC}^0\) cut. If \(w_n\) is the first trial bit, then the fixed clear address \(10\cdots0\) restricts every coherent cut to the parity of \(x_1,\ldots,x_n\). Its sparse board also has one cover for each pin word, and the home-slot flag for \(w_n\) equals the same parity. For every fixed depth \(d\ge2\), both the reverse-order cut and any cover selector therefore require \(\exp(\Omega_d(n^{1/(d-1)}))\) gates, with unbounded fan-in and input negations. The residual witness path has the same width in forward and reverse. An explicit restriction for each order gives a bound in terms of the largest distance of a scanned vertex to the already scanned vertices or the seed. [Witness-order theorem and full model](witness-frontier-boundaries.md) · [Håstad's parity bound](https://johanhastad.se/largesmalldepth.pdf)

For ordinary circuits, evaluating every triangular rule in dependency order uses the sum of the rule sizes, by copying already computed wires into later gates. Comparison and the phase mask add \(O(p+1)\) gates to build a cut in any order. On the parity family this gives linear-size ordinary cuts, and the sparse transfer gives linear-size cover selectors. Adaptive bisection does not preserve the depth of the original query. The upper bound explains why triangular local rules alone cannot yield an unrestricted superpolynomial lower bound measured in the size of their circuit descriptions.

## Raw time and the remaining gap

For \(K=2^p\), the ordinary forward-binary encoding allocates \(8K\) layers per pin word, with identity padding outside the required transitions. It uses \(a+p+4\) bits for time including a terminal bit, and two bits for the four states. The clear scan reads the \(a\) pin bits and \(p\) trial bits directly from the layer address. Its phase tag and query state are fixed. The transition circuit performs the CNF check on these same pins and trial bits. The exponentially many layers and the test list are semantic objects. Their succinct descriptions, the verified width certificate, and the emitted gate lists are the actual data. [Binary alignment and gate budget](symbolic-witness-frontier.md)

Exact suffix computation is a sufficient condition. An explicit bounded-occurrence pinned 3-CNF with an always-available zero witness has a simple coherent cut in every order, yet its exact tail at address one is NP-complete as a uniform family. There is also an unconditional parity restriction of this exact tail at fixed depth. This separates the exact-tail strategy from finding any coherent cut even when feasibility is trivial. For arbitrary formulas the first clear address decides feasibility, so a universal ordinary small-cut bound for the unrestricted SAT family already requires the corresponding nonuniform SAT upper bound. The remaining question is a structural condition that produces an arbitrary coherent cut for a substantially broader class of total search relations, beyond computing the full exact tail or being supplied a witness circuit. [Fallback family and reductions](witness-frontier-boundaries.md) · [Unrestricted family and the first address](ordered-cut-witness-search.md)

Lean checks the canonical finite cut, the promise transfer through the shared query, the first-failure comparison, the guarded-program feasibility and suffix recurrences, and the signing parity substitution. The per-layer gate lemma gives nine gates per state after sharing the guard, address and successor wires. CNF-to-program conversion, the remaining width and gate calculations, ordinary binary padding and asymptotic bounds are proved in the text. The d-DNNF size theorem and the parity size lower bound use the cited primary sources. [Guarded-program recurrence and gates](GuardedWitnessThreshold.lean) · [Graph parity substitution](SignedGraphWitnessProjection.lean)

## Lean reproduction

Use the checkout containing these sources. From its root, the following builds only the project interfaces and research modules used here, with the pinned Lean and Mathlib versions.

```sh
cd lean
lake exe cache get
lake build +PEqualNP.Defs:olean +PEqualNP.Search.Helpers.Graph:olean +PEqualNP.Outside.L_lib_823:olean
lake env sh -eu -c '
  build="$PWD/.lake/sparse-witness-audit"
  mkdir -p "$build"
  export LEAN_PATH="$build:$LEAN_PATH"
  for module in CutWitnessSearch GuardedWitnessThreshold TriangularWitnessTail \
    LayeredCutGraph OrderedCutBlock OrderedCutFromWitness OrderedWitnessCut OrderedTailCut \
    ResolutionWidthTripleCover SparsePromiseTransfer SparsePromiseCmp \
    OrderedSparseWitnessBridge SignedGraphWitnessProjection
  do
    lean -j1 --root=../research -o "$build/$module.olean" "../research/$module.lean"
  done
'
```

The checkpoint accompanying this work contains the list of audited declarations and the output of Lean's axiom audit.
