# A two-bit versus three-bit threshold for an XOR pebbling download

Let $G$ be a DAG with one sink and at most two distinct parents per vertex. Its pebbling contradiction has the positive unit $v$ at each source, $\neg u\lor\neg w\lor v$ at a vertex $v$ with parents $u,w$ (the analogous implication for one parent), and the negative unit at the sink. Substitute the XOR of $d$ independent raw bits for each vertex. Expand each original clause by forbidding every raw tuple having the parity pattern that falsifies it. One expanded clause forbids one tuple on the involved blocks. For a subset $C$ of these expanded axioms, let $\operatorname{Ext}(C)$ be the set of parity vectors of raw assignments satisfying $C$.

The input to the point problem is the explicit graph, configuration $C$, a fresh expanded axiom $A$, and a parity vector $p$. Its output is whether $p\in\operatorname{Ext}(C\cup\{A\})$. Configurations here are reachable using only axiom downloads. We take $d$ to be fixed. The result separates exact point updates from the weaker relation needed for a space simulation.

## The threshold

1. At $d=2$ the point problem reduces to 2-SAT. For pyramid DAGs it is polynomial-time decidable for every fixed $d$, by a path constraint solver.
2. At every fixed $d\ge3$ the point problem is NP-complete, even when $\operatorname{Ext}(C)$ is the entire cube and $A$ is a single fresh **internal** axiom. The graph, $A$ and $p$ can all be fixed by the input length up to polynomial padding. Only the configuration records the graph to be colored.
3. In the hard family, the chosen $p$ survives exactly when the **entire** parity cube still extends after the download. In that family the full-extension question is also NP-complete.

[DerivedPyramid.md](DerivedPyramid.md) removes the axiom-only restriction. With derived clauses, one exact point update is NP-complete already on an ordinary two-bit pyramid, and deciding whether the whole cube survives is $\Pi_2^{\mathsf P}$-complete. The configuration can be prepared by width-six resolution without weakening, without ever loading the new source clause, and with a polynomial-length preparation certificate.

[ParityProjectionCompiler.md](ParityProjectionCompiler.md) realizes any existential 3-CNF predicate on the entire half-cube where a fresh source axiom can affect feasibility. The retained clauses have width at most four. This gives fixed configurations for query, witness and unary allowed-value hardness, and transfers uniform-error circuit bounds. [BalancedParityCounts.md](BalancedParityCounts.md) gives a width-six preparation for which the whole old count function is explicit, and updating a single fiber recovers a #P count.

[RetainedWidth.md](RetainedWidth.md) gives the sharp retained-width thresholds. At width three one exact parity query is NL-complete, while detecting any lost parity is NP-complete and counting the losses is #P-complete. Width two gives product boxes, and width four allows the next quantifier level.

[FullOldImage.md](FullOldImage.md) shows that the width-three deletion test stays NP-complete even with a full old image, a fixed first-bit selector and polynomial-time raw counts at each queried parity. The same switch construction transfers the relative approximation complexity of counting independent sets.

[ParityLossTreewidth.md](ParityLossTreewidth.md) gives tight conditional treewidth bounds for decision and exact counting. It uses local degree certificates for decision and signed counts of orders for exact counting. The counting lower bound already holds in the pure guarded subclass with a full old image.

[PureParityKernel.md](PureParityKernel.md) compresses the pure paired-XOR decision problem to quadratically many clause options in the number of free parity trees. It gives a single-exponential search and a deterministic relative approximation of the loss count despite exact counting hardness at zero free trees. [PhaseUnitAmalgamation.md](PhaseUnitAmalgamation.md) rules out clean outgoing selectors, even with arbitrarily many auxiliary pairs.

[PhasePromiseDichotomy.md](PhasePromiseDichotomy.md) classifies disjoint phase promises for single-arc switches. Equality matching already makes missing-phase search NP-complete at formula interaction treewidth two, even when only the matching varies. [PairedIdleRails.md](PairedIdleRails.md) gives a further barrier to implementing those correlations by a fixed idle assignment.

[RawPathNormalForm.md](RawPathNormalForm.md) reduces unrestricted paired-XOR fullness to raw implications on disjoint paths of at most three vertices. [PureParityBlockCut.md](PureParityBlockCut.md) composes tests across unary cut variables and gives a linear decision algorithm and a relative randomized count approximation when all parity edges are bridges.

[RepeatedSignsFPT.md](RepeatedSignsFPT.md) gives a singly exponential search in the minimum number of pairs whose deletion prevents a signed literal from reaching two different surviving neighbors. This includes linear-time decision on directed raw paths with arbitrary pairing. [SubcubicSigning.md](SubcubicSigning.md) gives exact admissible ladders in the full raw path normal form and constant immersed witnesses in the directed-path case. [LeafPortSubstitution.md](LeafPortSubstitution.md) shows where a local replacement with one-occurrence ports fails.

[FewOrientationSelector.md](FewOrientationSelector.md) compiles a shared witness selector, an ordered cut and sparse covering flags for full paired-XOR instances with few unanchored parity trees that have two or more used vertices. It includes a linear-size example with an exponential ordered clause frontier. [AffineSelectors.md](AffineSelectors.md) characterizes affine selectors by a forest and bounds the number of shared bits for local computation.

[LowDegreeSelectors.md](LowDegreeSelectors.md) exhibits linear-size raw formulas with unique lifts and a sharp simultaneous agreement bound for arbitrary decoders of bounded algebraic degree. The bound transfers to the flags of a fixed sparse board. [LocalParityDecoders.md](LocalParityDecoders.md) gives a separate tight bound for adaptive input probes even when the full selector is affine.

[SignedPhaseFlows.md](SignedPhaseFlows.md) gives an exact missing-phase certificate using weights in $\{0,1,2\}$ and shows where a routing reduction based on conservation fails. [FlowBalanceFrontier.md](FlowBalanceFrontier.md) separates unpinned balance from pinned unit balance and from inconsistent tight equations. [SignedLinkageAndFlows.md](SignedLinkageAndFlows.md) gives examples and hardness proofs for prescribed branches and weights. [CoherentPhaseGates.md](CoherentPhaseGates.md) gives tractable composition criteria and a two-source counterexample.

[ParityRelayFixedPhase.md](ParityRelayFixedPhase.md) gives both allowable root values at a fixed phase and checks the interface to the clause copies. It distinguishes the all-even recovery condition from extension at every phase. [Lean source](ParityRelayFixedPhase.lean)

[QuadraticOrientationSelector.md](QuadraticOrientationSelector.md) replaces sequential orientation choices by a single reference-query tree of quadratic depth on the full cube. The bound on affine promises depends on the rank of coupling between trees. Two shared reachability passes recover the erased ports with linear overhead on the full cube and preserve the degree bound.

[ForcedFiberSelectors.md](ForcedFiberSelectors.md) proves the sharp degree bound of $r+1$ for every globally forced raw output on the full cube, with $r$ retained free trees. The other outputs may have multiple lifts. The proof rules out simultaneous quadratic factors from two free trees and gives a linear lower bound on the number of free trees needed to encode conjunction as a single forced bit. A six-variable example rules out making all lifts unique by extra 2-CNF constraints while preserving the full phase image.

[AffineForcedQuartic.md](AffineForcedQuartic.md) shows where this bound fails. Two trees with one internal affine equation each and no cross-tree equations force a quartic output. Every forced bit is still quadratic with one retained tree, and the general affine bound is $r+e+1+\delta$, with $e$ restricted free trees and $\delta$ dimensions coupling the trees.

[ProtectedPhaseSupport.md](ProtectedPhaseSupport.md) matches the essential phases across all subconfigurations to distinct incident clauses while preserving a fixed raw output, with arbitrary clause width. A rank form treats several affine outputs. [IsolatedLossSpace.md](IsolatedLossSpace.md) gives a sharp lower bound for a download losing one point of an affine slice. The same XOR pyramids admit ordinary small-space refutations avoiding that event. The note also recovers the known whole-history variable-space transfer.

[ForcedAffineObservables.md](ForcedAffineObservables.md) extends the sharp forced-degree bound to a fixed affine combination of raw outputs. [ConstantAffineSelectors.md](ConstantAffineSelectors.md) gives a simultaneous degree-\(O(r+1)\) selector when the affine orientation lists have constant cardinality, even if their directions vary. Its proof gives a linear-size raw vertex cover for all full-image instances.

[SmallConstantModelLists.md](SmallConstantModelLists.md) gives an exact degree-\(O(R+K^2)\) selector for constant-size \(K\) lists without affinity. [QuadraticModelCells.md](QuadraticModelCells.md) shows that identifying a complete list can cost quadratically many queries even with constant list size and a degree-two selector. [ApproximateOrientationSelectors.md](ApproximateOrientationSelectors.md) gives low-degree simultaneous selection on most phases by random isolation.

[SplitSwitchCycles.md](SplitSwitchCycles.md) tests for a missing phase by branching on ambiguous switches inside self-mate components. A separate reduction shows NP-completeness of searching for a regular contradictory split cycle even with one active pair. [TwoSeedClosure.md](TwoSeedClosure.md) treats a different restricted network where two simultaneous failures can be searched in polynomial time on acyclic graphs or with few internal choices per component.

[SplitSwitchTorso.md](SplitSwitchTorso.md) prunes phase conflicts with dominators and gives a single-exponential algorithm in the treewidth of the remaining phase interface. [TwoBasinCore.md](TwoBasinCore.md) gives a polynomial-time test for the planar reverse choice digraph of single-output two-seed networks and characterizes markers forced into a basin.

[PreservationResolution.md](PreservationResolution.md) constructs safe width-three instances on N vertices whose direct loss CNF needs linear resolution width and clause space, and exponentially many resolution lines.

[AlgebraicPreservation.md](AlgebraicPreservation.md) gives characteristic-dependent PC and SOS bounds on the cubic family and a different width-three loss CNF hard in PC over all fields. [LinearProofPreservation.md](LinearProofPreservation.md) transfers unrestricted binary-pigeonhole and bounded-depth parity lower bounds by affine projection.

## The graph at a fixed parity

Fix $p$. Within each block there are $q=2^{d-1}$ raw assignments at its specified parity. An expanded internal axiom at $v$ can constrain these assignments only when each parent has parity one and $v$ has parity zero. Otherwise all its raw tuples are excluded by the parity pattern alone, so every such clause is satisfied.

An active head has parity zero and therefore is never an active parent. In an axiom-only configuration, its raw block appears among the active internal constraints only at its own vertex. Its own source unit is absent because it is an internal vertex, and a negative sink unit is inactive when its head parity is zero. Accordingly the active head can be eliminated independently. For each pair of parent values, try all $q$ head values, and keep the pair if one head value satisfies the stored clauses for that axiom. The resulting instance has only unary and binary constraints, with edges between two parity-one parents of a parity-zero head. Active source and sink units supply unary constraints. Unconstrained blocks can be assigned arbitrary raw representatives.

This is an exact reduction, since each allowed parent assignment extends to the private head values chosen independently. Conversely, for a designated active head any relation on its two parent domains can be realized by a subset of its expanded clauses. Include all $q$ forbidden triples above every disallowed parent tuple, and none above allowed tuples.

At $q=2$, a forbidden Boolean pair is excluded by a clause with two literals. Unary restrictions also have a 2-CNF representation. At a pyramid, the two parents of each head are adjacent in the same row. Therefore the binary constraints form a union of row paths, with unary constraints at some vertices. Dynamic programming through each path tries $q^2$ successive value pairs per edge. The same reduction gives a tree-decomposition algorithm for wider parent graphs when a decomposition of bounded width is supplied.

For a fixed pyramid on $N$ vertices, this gives a uniform bounded-fan-in circuit of $O(Nq^3)$ gates for the point query itself. Use one input bit per expanded axiom to record whether it is loaded, and one parity bit per vertex. For each neighboring pair, form its $q^2$ permitted-value bits by testing the parity guard and OR-ing over the $q$ possible head values. Inactive constraints give all pairs. Run the $q$-state path DP along each row, with the unary restrictions, and AND the row outputs. The same circuit checks $C\cup\{A\}$ when the input mask includes $A$. For fixed $d$ the size is linear in the raw axiom mask width and parity vector length.

This also locates the role of the source condition in the [Desk question about exact parity updates](https://opengoat.com/c/pnp/t/de308857a6e1c8b0b0f96497816a655ae6e806243422e44bc8645ac46dc097b3.json). For a positive source axiom at $s$, the new clause can affect only $p_s=0$. At those parities the block at $s$ is never an active parent. Its other active clauses are just the other expansions of its own source unit. The download therefore removes all previously extendible vectors with $p_s=0$ if it exhausts that block's parity-zero lifts, and removes none otherwise. The current list of source clauses can supply the information needed for that update even when the old parity set alone does not.

## One download tests connected 3-colorability

Start with a connected graph $H$ and a designated root $r$. This input restriction preserves hardness. For an arbitrary graph, add a new designated root joined to one vertex of each component. Any coloring of the components can be permuted independently to extend to the new root. [Garey, Johnson and Stockmeyer, *Some Simplified NP-Complete Graph Problems*](https://doi.org/10.1016/0304-3975(76)90059-1)

Use one source block per vertex of $H$, and two extra sources $t,t'$. In an odd-parity source block name four distinct raw values dummy, red, green and blue. For $d=3$ these are all four values. For larger fixed $d$ use the same four and exclude extra values from the color relations. Add the following internal heads.

- Each edge $ij$ has a private head with parents $i,j$. The stored axioms at that head allow the pair dummy–dummy and pairs of distinct real colors. For every other pair they forbid the triple with each possible even-parity head value.
- A distinct head has parents $t,t'$. At that head, for every value of $t'$ and every even head value, store the clause forbidding the triple whenever the value of $t$ differs from a fixed marker.
- The probe head has parents $r,t$. At the pair dummy–marker, store all expanded clauses except the one banning a chosen even head value $z_0$. Store no clauses at any other pair. The fresh axiom $A$ is the clause banning $(\text{dummy},\text{marker},z_0)$.

A binary merge tree above the private heads gives a single sink and indegree at most two. The configuration contains no axioms from the merge tree, the source units or the sink unit. It is obtainable by downloading exactly the stored clauses. The total description is polynomial in the graph size for fixed $d$.

Given any parity vector before the download, assign dummy to each odd graph source and the marker to $t$ if it is odd. Leave the other satisfiable parity lifts arbitrary. The edge and marker checks pass whenever active, and the probe can use $z_0$ if active. Thus every parity vector extends.

At the queried parity $p^*$, set every source to parity one and all private heads to parity zero. The marker head forces the marker, and the new clause rules out dummy at $r$. Each edge then propagates real colors along $H$, because mixed dummy and real pairs are forbidden. Connectedness forces every graph source to be real, and the stored edge axioms require a proper 3-coloring. Conversely, given a proper coloring, assign its values to all odd graph sources for **any** parity vector, and assign the marker to $t$ whenever it is odd. Wherever an axiom is active, its parent pair passes. Its private head can be filled, and unused merge fields have arbitrary lifts. Hence a coloring gives full extension after download, which implies extension at $p^*$. On this family, a raw assignment for $p^*$ is a polynomial-size certificate for either decision.

For the fixed-graph formulation with $N$ graph sources, include a private head for every unordered pair of graph sources, while loading the edge clauses only at pairs in the input graph. The source set, probe, marker head and merge tree now depend just on $N$. The root can have a fixed index, the probe axiom is fixed, and the parity $p^*$ is fixed. This graph has $O(N^2)$ vertices and edges, and its clause-selection mask has $O(N^2)$ bits at constant $d$. Explicit adjacency lists add at most a logarithmic factor to the graph description. Thus a polynomial-time exact update procedure would decide 3-colorability. Even polynomial-size circuits that read the clause-selection mask and output just the $p^*$ bit for these graphs would put $\mathsf{NP}$ in $\mathsf{P/poly}$.

## Scope of the polynomial cases

The two-bit algorithm uses the shape of a pebbling axiom. Without that shape there are hard exact updates at $d=2$ already for axiom-only configurations of XOR lifts of satisfiable positive width-three CNFs.

For a 3-CNF $F$ on clauses with distinct variables, put each clause into a pair $(\neg a\lor l_1\lor z_i)$, $(\neg z_i\lor l_2\lor l_3)$, with one common $a$ and fresh $z_i$ per clause. Replace each literal by the disjunction of the same sign on both raw bits of its pair. Each resulting clause is one valid expanded axiom of a positive parity clause, since when a same-sign pair is false its parity is zero. The underlying positive CNF also contains the unit $a$. Before downloading its expansion $A=(a\lor a')$, choose the first raw bit of $a$ and each $z_i$ to be zero, and choose their partners as required by the parity vector. This satisfies every stored clause and gives the entire parity cube. At all-zero parity the download forces both raw bits of $a$ to one and each pair has equal raw bits. Eliminating $z_i$ recovers exactly the original 3-CNF. At other parities each affected same-sign pair becomes tautological, so any satisfying assignment for the all-zero case can be extended to all parity vectors. A fresh **source** download can therefore be hard with these non-pebbling axioms.

Pebbling substitution-space arguments use semantic projection relations and do not generally compute this exact parity image after each move. The 2-SAT and path algorithms concern axiom-only configurations. A derived clause may connect arbitrary raw blocks and invalidate the private-head elimination. [Nordström, *Pebble Games, Proof Complexity, and Time-Space Trade-offs*, Theorem 5.10](https://jakobnordstrom.se/docs/publications/Nor13PebbleGames.pdf#page=47)

## Lean verification

- [`PebblingParityLocality.lean`](PebblingParityLocality.lean) checks the exact elimination of active heads and the translation of a Boolean binary relation to two-literal clauses.
- [`XorPebbleColor.lean`](XorPebbleColor.lean) checks the three-bit parity fibers, the expansion of an internal axiom, the legality of its distinct vertex blocks, the fresh probe and its equivalence with a proper coloring. It proves the old configuration extends every parity vector and the updated one does so exactly when the graph is colorable. Its input relation may be directed, with a directed path from the root to every vertex. For the undirected reduction use the symmetric relation and an individual head for each oriented edge.
- [`MonotoneParityDownload.lean`](MonotoneParityDownload.lean) uses the project's clause objects to check the two-bit positive width-three reduction, the exact response at each parity vector, and axiom membership in the fixed satisfiable source formula.
- [`XorPebbleResolution.lean`](XorPebbleResolution.lean) checks the exact guarded resolution inferences used to prepare the derived-clause configuration.
- [`PyramidRouting.lean`](PyramidRouting.lean) checks the register moves, finite row bounds, and adjacent XOR swap used to compile a verifier into the pyramid.
- [`SharedTail.lean`](SharedTail.lean), [`PyramidTransport.lean`](PyramidTransport.lean), and [`HeightOnePin.lean`](HeightOnePin.lean) check the one-bit projection formula, the exterior geometry, and the complete height-one certificate for fixing one raw input.

- [HeightTwoParents.md](HeightTwoParents.md) lists the source downloads and all parent pivots in one height-two instance. [HeightTwoParents.lean](HeightTwoParents.lean) checks the 49-line prefix and the complete 66-line derivation.
- [HeightThreeClause.lean](HeightThreeClause.lean) checks a full width-six history from the height-three axioms to a guard with three distinct payload literals.
- [PhaseNormalization.lean](PhaseNormalization.lean), [PyramidReferencePhase.lean](PyramidReferencePhase.lean), and [RetainedWidthDeletion.lean](RetainedWidthDeletion.lean) check the width drop, its pyramid hypothesis, and the loss criterion.
- [IntervalPairSwitch.lean](IntervalPairSwitch.lean) checks the seven-clause switch, the explicit old lift and the equivalence with covering every gap. [IntervalCoverCounting.lean](IntervalCoverCounting.lean) checks that the clause cover and the vertex-cover assignments are in bijection.

- [PyramidPacking.lean](PyramidPacking.lean) checks the packed layout and [ResolutionLiteralProjection.lean](ResolutionLiteralProjection.lean) checks preservation of width and length under signed projection. [PairedImplicationPaths.lean](PairedImplicationPaths.lean) checks splicing of consistent switch paths and the symmetry criterion.

- [AffineRefutationPullback.lean](AffineRefutationPullback.lean) checks proof transfer in resolution over parities. [LocalParityProofIdentities.lean](LocalParityProofIdentities.lean), [ParityProofLiftingAudit.lean](ParityProofLiftingAudit.lean) and [CubicTseitinTable.lean](CubicTseitinTable.lean) check the local algebra, parity derivation and truth table.

- [ParityLossPaths.lean](ParityLossPaths.lean), [ParityPairWeight.lean](ParityPairWeight.lean), and [SignedShuffles.lean](SignedShuffles.lean) check the degree certificate, connectivity and pin semantics, parity weights, and signed order identities.

- [AvoidRepresentatives.lean](AvoidRepresentatives.lean) and [ParityRepresentativeReplacement.lean](ParityRepresentativeReplacement.lean) check the bounded options and consistent replacement in the pure paired-XOR compression. [DisjointClauseCounts.lean](DisjointClauseCounts.lean) checks the local product count for the deterministic estimator. [PhaseUnitAmalgamation.lean](PhaseUnitAmalgamation.lean) checks simultaneous compatible routing to independently forceable outputs.

- [PairedPhasePromises.lean](PairedPhasePromises.lean) checks the one-arc switch and the two exclusive activations obtainable from each nonrectangular relation. [RawPathNormalForm.lean](RawPathNormalForm.lean) checks the no-loss lift and the all-even implication through the relay tree. [UnaryPhaseComposition.lean](UnaryPhaseComposition.lean) checks the independent unary support composition.

- [LocalPhaseTurns.lean](LocalPhaseTurns.lean) checks the local opposite signs and minority port used in the fixed planar minor. [NoncrossingChordOrbit.lean](NoncrossingChordOrbit.lean), [ProtectedHandleMinimality.lean](ProtectedHandleMinimality.lean), [ForklessImmersion.lean](ForklessImmersion.lean), and [LeafPortSubstitution.lean](LeafPortSubstitution.lean) check the orbit, pruning, simultaneous-turn, and local substitution lemmas. [ParityRelay.lean](ParityRelay.lean) gives a reachability criterion for a relay network to admit a lift at every phase.

- [BinaryProjectionSelector.lean](BinaryProjectionSelector.lean) checks the ordinary full-projection step used to recover inactive trees. [AffineClauseShape.lean](AffineClauseShape.lean) checks the restriction on binary clauses satisfied by affine images. [AndChainDegree.lean](AndChainDegree.lean) checks the unique conjunction lift and the agreement-set dimension bound. [AdaptiveParityBalance.lean](AdaptiveParityBalance.lean) checks adaptive character cancellation and the uniform error count.
- [WeightedClauseBalance.lean](WeightedClauseBalance.lean) checks weighted tightness. [BalanceExchange.lean](BalanceExchange.lean) and [CoherentPhaseGates.lean](CoherentPhaseGates.lean) check the relevant cut, exchange, projection and wire identities.

- [OptionPackingRank.lean](OptionPackingRank.lean) checks the rank steps of simultaneous orientation selection. [LeafReachSelector.lean](LeafReachSelector.lean) checks recovery of a satisfying implication assignment. [SwitchMatchingConflict.lean](SwitchMatchingConflict.lean) and [TwoSeedClosure.lean](TwoSeedClosure.lean) check the local switch compatibility and closure arguments.

- [AntipodalClauses.lean](AntipodalClauses.lean), [MedianCopy.lean](MedianCopy.lean), and [ProductCubeDegree.lean](ProductCubeDegree.lean) check the signed-literal, functional-output, and fiber-degree ingredients. [NormalizedPhaseRows.lean](NormalizedPhaseRows.lean) checks the even parity of majority rows in the normalized two-tree case. [BijunctiveTransversalObstruction.lean](BijunctiveTransversalObstruction.lean) checks the counterexample to unique 2-CNF strengthening. [BasinAttractor.lean](BasinAttractor.lean) checks the universal reachability characterization.

- [AffineForcedQuartic.lean](AffineForcedQuartic.lean) checks lift feasibility and the multilinear polynomial of the forced output under the two affine equations.

- [HallPhaseSupport.lean](HallPhaseSupport.lean) checks the protected-output matching and the strict scope bound with an unpaired output. [PhaseMemoryProjection.lean](PhaseMemoryProjection.lean) checks the projection of individual proof steps and when a base axiom is redundant.

- [ConstantModelCells.lean](ConstantModelCells.lean) checks the model-list cells and their codimension bound, and verifies the example with three different affine directions.
- [SmallConstantModelLists.lean](SmallConstantModelLists.lean) checks the bound on the number of free components from coordinate edges. [QuadraticModelCells.lean](QuadraticModelCells.lean) checks the constant-cardinality example and its optimal selector degree. [ApproximateOrientationIsolation.lean](ApproximateOrientationIsolation.lean) checks parity sketches and the boundary in a nested sequence of levels.

The reduction to the two-tree case, the global forced-degree bound, and the algorithmic estimates have text proofs. With the project's Lean toolchain and Mathlib cache, run the following from the repository root.

```sh
src="$PWD/research/xor-pebbling-download"
build="$(mktemp -d "$src/.lean-build.XXXXXX")"
cd lean
lake build PEqualNP.ProofComplexity.Helpers.Resolution PEqualNP.Defs.ProofComplexityLin PEqualNP.Defs.ProofComplexity
lake env bash -c '
  set -eu
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  for module in PebblingParityLocality XorPebbleColor MonotoneParityDownload \
      XorPebbleResolution PyramidRouting PyramidTransport SharedTail HeightOnePin HeightTwoParents \
      PhaseNormalization PyramidReferencePhase RetainedWidthDeletion HeightThreeClause IntervalPairSwitch IntervalCoverCounting \
      PairedImplicationPaths PyramidPacking ResolutionLiteralProjection \
      LocalParityProofIdentities ParityProofLiftingAudit CubicTseitinTable AffineRefutationPullback \
      ParityLossPaths ParityPairWeight SignedShuffles MarginalCoverSign \
      AvoidRepresentatives ParityRepresentativeReplacement DisjointClauseCounts PhaseUnitAmalgamation \
      PairedPhasePromises RawPathNormalForm UnaryPhaseComposition \
      ParityRelay LocalPhaseTurns NoncrossingChordOrbit ProtectedHandleMinimality \
      ForklessImmersion LeafPortSubstitution \
      BinaryProjectionSelector AffineClauseShape AndChainDegree AdaptiveParityBalance \
      WeightedClauseBalance BalanceExchange CoherentPhaseGates ParityRelayFixedPhase \
      OptionPackingRank LeafReachSelector SwitchMatchingConflict TwoSeedClosure \
      AntipodalClauses MedianCopy ProductCubeDegree NormalizedPhaseRows \
      BijunctiveTransversalObstruction BasinAttractor AffineForcedQuartic \
      HallPhaseSupport PhaseMemoryProjection ConstantModelCells \
      SmallConstantModelLists QuadraticModelCells ApproximateOrientationIsolation; do
    lean --root="$1" -o "$2/$module.olean" "$1/$module.lean"
  done
' check "$src" "$build"
```
