# Ordered cuts with rank bounds and forced probes

This review collects the checked finite proofs and mathematical notes for succinct nondecreasing transition words. It covers ordinary trajectory rank promises, coherent cuts, and the difference between one graph per input and a graph shared across inputs.

- [Rank bounds](ordered-rank-upper.md) and [forced replay](ordered-rank-replays.md) give the hierarchy bounds and a four-state, three-generator forced readout.
- [Two-generator obstruction](ordered-two-generator-barrier.md) gives the local-query lower bound, with a single-instance counterexample when the high track can merge.
- [Words without idle gaps](ordered-dense-rank.md) gives rank compression and the exact no-identity four-state level under the endpoint promise.
- [Complementary probes and round bounds](ordered-complementary-probes.md) removes that endpoint promise for paired probes and bounds the number of rounds on independent tables.

The finite Lean declarations were checked with Lean 4.36.0. The asymptotic bounds, succinct addressing, and oracle arguments are in the linked notes. The audit commits preserve the checker invocations and axiom output.

- [Rank and three-generator replay audit](https://github.com/Fabnil/pequalnp-proofs/commit/a1cd5bdd98750fa6b0ed63b2c3d2fc72f6f53d4c)
- [Binary state count and rank defect audit](https://github.com/Fabnil/pequalnp-proofs/commit/3a0ed2d9358cd41c8df46d8a4d8243b5d50d0fcd)
- [Idle frontier audit](https://github.com/Fabnil/pequalnp-proofs/commit/367c2578c3dc1163fcfe526cc5c820f4c1206a40)
- [Complementary probes and finite weighted loss audit](https://github.com/Fabnil/pequalnp-proofs/commit/72cb207ed10b633acd6c4ecc42e297bf5e63b47b)

The separate upstream card proposals can be followed in [the existing project discussion](https://github.com/open-goat/pequalnp-proofs/discussions/21642#discussioncomment-20012451).

## Fully adaptive access

- [Threshold packing](ordered-threshold-packing.md) puts a polynomial collection of independent answers into comparisons forced by one word over the tables 0002 and 1233. It attains the order of the round lower bound on that collection. The finite safety and opposite trajectory claims are checked in [OrderedThresholdPacking.lean](OrderedThresholdPacking.lean). [Axiom audit](ordered-threshold-packing-audit.log)
- [Fully adaptive barrier](ordered-adaptive-barrier.md) rules out a universal one-shared-graph compiler for an exponentially addressed family of independent tables, even if it chooses the two tables using relative NP preprocessing. The proof uses a compact hard block to select the ordinary advice case.
- [Sparse tables and shared advice](ordered-sparse-advice.md) proves the finite shared-advice bound and records the two exceptional alphabets' positive sparse constructions. It also gives a direct finite completion of the fully adaptive barrier.

To recheck the threshold files, enter `lean/` at this PR's head with its pinned Mathlib environment. Build `OrderedSmallGenerators`, `OrderedUnanchoredReplay`, and `OrderedThresholdPacking` in that order from `../research`, putting their oleans in one directory on `LEAN_PATH`. Then run `lake env lean ../research/OrderedThresholdPackingAudit.lean`. The new oracle and entropy arguments are mathematical proofs in the notes.

## Guarded replay with two generators

[Guarded replay and shared seeds](ordered-gray-guards.md) gives a bounded first-bucket construction. The graph is safe on every table and every seed. Every cut reports the empty-row predicate at the probe of an exact block. A descending label across an exact reverse row locates a witness. There is also a shared random-seed argument for arbitrary tables. The bucket addressing and sampling bounds are written proofs.

The finite layers are in [OrderedGrayGuards.lean](OrderedGrayGuards.lean) and [OrderedGuardedReplay.lean](OrderedGuardedReplay.lean). From the pinned Lean environment, build OrderedSmallGenerators, OrderedBinaryReplay, OrderedReplayProbe, OrderedGrayGuards and OrderedGuardedReplay in that order, writing their oleans to a directory on LEAN_PATH. Run [OrderedGrayGuardsAudit.lean](OrderedGrayGuardsAudit.lean) with that path. [Axiom output](ordered-gray-guards-audit.log)

## Minimum width for two transitions

- [Five states with idle steps](ordered-five-states.md) give deterministic forced replay for unrestricted counterexample counts. The four-state shared-graph oracle obstruction makes five minimal in that model. [Finite Lean theorem](OrderedFiveStates.lean)
- [Six states with compulsory letters](ordered-dense-six.md) use a nine-letter code for the earlier four-state replay. The note reduces any dense five-state compiler to the four-state oracle model, making six minimal there. [Finite compiler and cut lifting](OrderedDenseSix.lean)
- [Exact seed checking on four states](ordered-seed-selection.md) verifies the original random seed in the same graph. It gives a SAT-oracle conversion for an explicit cut circuit, a local certificate obstruction, and a reduction from long-stretch range avoidance. [Finite ordered-scan lemma](OrderedSeedCheck.lean)
- [Guard locality](ordered-guard-locality.md) bounds raw reads and address length for exact two-rail erasure. [Finite read lower bound](OrderedGuardLocality.lean)

The address calculations and oracle arguments are written proofs. To reproduce [the finite axiom audit](ordered-width-audit.log), use Lean 4.36.0 and the pinned Mathlib environment. Build OrderedSmallGenerators, OrderedBinaryReplay, OrderedReplayProbe, OrderedGrayGuards and OrderedGuardedReplay, then the four new Lean modules, putting their oleans on LEAN_PATH. Run [OrderedWidthAudit.lean](OrderedWidthAudit.lean) in the same environment.

## Compact verifiers and supplied graphs

- [Compact shared graphs](ordered-dense-compact.md) strengthens the dense width-five upper to a single common suffix index plus NP. For an ordered fixed-state probe with a known first negative, the minimum compact width is 3, 4 or 6 depending on the stated hierarchy equalities. The note also distinguishes ordinary circuit size from uniform synthesis. [Exceptional classification and advice lower-bound paths in Lean](OrderedDenseAdvice.lean)
- [Dense threshold packing](ordered-dense-threshold.md) gives an exact contrast for graphs varying with their instance. Two compulsory letters on five states force a single \(\Sigma_2^{\mathsf P}\)-hard label, and adaptive labels recover a full \(\Delta_3^{\mathsf P}\) computation. [Finite proof](OrderedDenseThreshold.lean)

The compact equivalences, succinct decoding and oracle bounds are written proofs. Compile OrderedDenseAdvice and OrderedDenseThreshold with the pinned Lean environment and place their oleans on LEAN_PATH. Run [OrderedCompactAudit.lean](OrderedCompactAudit.lean) for [the axiom output](ordered-compact-audit.log).

## Mixed four-state graphs and common seed search

- [Setup round lower bound](ordered-mixed-query-rounds.md) gives the nearly linear bound \(R\log_2(Q+1)\ge (1-o(1))n\) for raw tables with \(n\)-bit block addresses. A single common setup uses at most \(Q\) parallel \(\Sigma_2\) queries per round. Even fully adaptive counting queries after setup cannot avoid the bound. It applies to mixed portfolios when the common cutoff indices are produced by that setup.
- [Deterministic selection under row structure](ordered-seed-structure.md) gives two shared four-state graphs under polynomial rank of the failure matrix or a covering condition on dense rows. The algorithms find the basis or representatives by checking raw cells and use \(\mathsf{FP}^{\Sigma_2}\) for common seed selection.

From the pinned Lean environment, compile [BatchedOracleMass.lean](BatchedOracleMass.lean) to an olean on `LEAN_PATH` and run [BatchedOracleMassAudit.lean](BatchedOracleMassAudit.lean). [Axiom output](batched-oracle-mass-audit.log). Lean checks the finite batch inequality and product-mass calculation. The hard subcube and complexity arguments, including the structured compilers, are written proofs.

## Fully adaptive setup with structured witnesses

- [Unrestricted setup rounds](ordered-adaptive-structured.md) proves the lower bound for witness CNFs increasing outside a small witness-dependent block set, for globally union-closed witness CNFs, and for antitone witnesses. The union-closed case uses a greatest model and an independent mask of live blocks to bound how many blocks need to change. [Finite live-mask proof](OrderedLiveUnion.lean) · [Axiom output](ordered-live-union-audit.log)
- [Seed search and fixed affine hitting sets](ordered-seed-generality.md) reduces dense \(\Pi_2\) search to good-seed selection when the family of partitions is supplied. It constructs one shared four-state graph when each row is sparse or contains a low-codimension affine coset.

Lean verifies the live-mask feasibility equivalence. The sparse restriction, unrestricted transcript argument and affine construction are written proofs.

### Two reads per fixed universal test

[The majority-closed case](ordered-adaptive-bijunctive.md) removes the round limit when all witness predicates are bijunctive, including when the verifier reads at most two raw bits after fixing its witnesses. For the live-repair search, a projected relation excludes the all-ones table only if it excludes a pair of its marks. [Missing-pair lemma in Lean](OrderedMajorityCover.lean) · [Axiom output](ordered-majority-cover-audit.log)

## Unrestricted deterministic common setup

[The full adaptive lower bound](ordered-adaptive-unrestricted.md) uses two conditional searches to keep a hard subcube after arbitrary common \(\Sigma_2\) preprocessing. For \(M=2^n\) independent addresses it requires at least \(M^{1-o(1)}\) shared setup queries with polynomial witness lengths and raw read bounds, even with fully adaptive counting-equality decoders. The lower bound covers the two-letter four-state portfolios, including mixed alphabets and the computation of necessary cutoff indices. A \(\Sigma_3\) setup or randomized zero-error \(\Sigma_2\) setup finds a good seed for the one-graph construction. [Lean tree and mass bounds](OrderedRepairTrees.lean) · [Axiom output](ordered-repair-trees-audit.log)

## Interleaving shared counting and quantified queries

- [Near-linear query lower bound](ordered-adaptive-near-linear.md) allows arbitrary polynomial width and arbitrary interleaving. It gives one table with \(2^n/\operatorname{poly}(n)\) erroneous addresses under the query budget stated there. [Sparse nonvanishing](ordered-signed-repair.md) explains the inclusion–exclusion repair, its application to four-state synthesis and the good-seed separation. [Mixed exact and prime-modular counting](ordered-mixed-prime-counting.md) gives a further polynomial-resource extension.
- Lean checks [the signed expansion and finite small-model theorem](OrderedAlgebraicRepair.lean), [the labeled trace probability](OrderedSignedTrace.lean) and [the disjoint-block degree lemma](OrderedBlockDegree.lean). To build the trace file, first compile OrderedRepairTrees.lean and put its olean on `LEAN_PATH`. [Expansion audit](ordered-algebraic-repair-audit.log) · [Trace audit](ordered-signed-trace-audit.log) · [Degree audit](ordered-block-degree-audit.log)
- [Arbitrary bounded-width witnesses](ordered-adaptive-fixed-width.md) rule out interleaving for all signed width-\(r\) CNFs with \(r\log n=o(n)\). A Horn strengthening around a feasible guide preserves nonvanishing, and the first missing cover bit can be found by a search independent of the guide. [Finite Lean proof](OrderedCoverStrengthening.lean) · [Axiom audit](ordered-cover-strengthening-audit.log)
- [The width-three theorem](ordered-adaptive-width-three.md) rules out arbitrary interleaving of shared counting-equality queries with \(\Sigma_2\) queries whose fixed-witness universal tests read at most three raw bits, without bounding the universal address length beyond polynomial. It reduces mixed clauses to Horn and positive clauses by fixing a small set of marked cells.
- [The algebraic repair lemma](ordered-adaptive-algebraic-setup.md) covers intersection-, union-, majority-closed, and affine witnesses, as well as sparse clause supports. [Finite Lean lemmas](OrderedClosurePolynomial.lean) check subset-sum isolation and the full monomial support of a Boolean delta. [Axiom audit](ordered-closure-polynomial-audit.log)
- [The counting-history lower bound](ordered-counting-history.md) permits arbitrary fixed-witness relations and forces at least \(2^{n-O(\log n)}\) possible common counting transcripts. [The exceptional alphabet notes](ordered-a1-cutoff.md) show which cut labels in shared synthesis can already be computed by quantified queries alone.

## Two dense generators and compact tables

- [Two-letter compilation](ordered-two-letter-compilation.md) realizes a catalogue of \(s\) ordered maps on \(m\) states using two compulsory nonidentity letters on \((2s+1)m\) states, including two identity entries in \(s\). It preserves the full product rank and cut labels by a retraction and dense macros. The succinct version gives PSPACE-complete forced probes and rank tests. [Lean](OrderedTwoLetterCompilation.lean) · [Axiom audit](ordered-two-letter-compilation-audit.log)
- [Compact counterexamples](ordered-opaque-compact-counterexamples.md) use Braverman's bounded-independence theorem to obtain polynomial-size table descriptions for every fixed opaque query budget. [The explicit-description criterion](ordered-compact-mask-boundary.md) proves the compatibility-query simulation and isolates a Horn obstruction to using only positive moments. [Lean](OrderedCompactMask.lean) · [Axiom audit](ordered-compact-mask-audit.log)
- [Compact seed cover](ordered-compact-seed-avoidance.md) gives a two-way connection with range avoidance for short listed rows. [The Weil argument](ordered-compact-weil-seeds.md) removes the row-weight restriction on a tuned polynomial-column family. [Lean affine-fiber lemma](OrderedSeedCover.lean) · [Axiom audit](ordered-seed-cover-audit.log)

## Linear compilation and one lost rank per transition

- [Linear sweep](ordered-linear-sweep.md) realizes any monotone transition using two fixed letters on \(11(2m-1)\) states and \(O(m)\) slots per transition, with exact image and coherent-cut preservation. [Lean](OrderedLinearSweep.lean) · [Audit](ordered-linear-sweep-audit.log)
- [Unit-defect alphabet](ordered-unit-step-barrier.md) needs three letters for universal compilation on chains with at least three states. Dense words over three such letters retain PSPACE-complete forced probes on linearly many states. [Lean obstruction](OrderedUnitStepBarrier.lean) · [Audit](ordered-unit-step-barrier-audit.log)
- [Two-letter trajectories and forced cuts](ordered-unit-defect-trajectories.md) compute suffixes using signed prefix comparisons. With binary widths, threshold trajectory is \(\mathsf{P}^{\mathsf{NP}^{\mathsf{PP}}}\)-complete and forced readout with full shifts and top forbidden is \(\mathsf{NP}^{\mathsf{PP}}\)-complete. [Lexicographic hardness proof](ordered-unit-defect-lexicographic.md) · [Lean threshold rule](OrderedClippedWalk.lean) · [Audit](OrderedClippedWalk.audit.log)
- [Shared shift graph](ordered-shift-shared-cut.md) forces arbitrary \(\mathsf{PP}\) languages with one graph per input length, a fixed probe state and an interval of starts. Two graph-specific integers reduce backward cuts to \(\mathsf{PP}\), yielding an exact equivalence with \(\mathsf{PP}\subseteq\mathsf{P/poly}\) for small indexed cut circuits. [Lean](OrderedShiftEnvelope.lean) · [Audit](OrderedShiftEnvelope.audit.log)

## Single starts and the five-state threshold

- [One start at rank two](ordered-rank-two-single-start.md) preserves the \(\mathsf{PP}\subseteq\mathsf{P/poly}\) criterion using an exact-count zero probe. Two complementary probes give a unique certificate for an exact count from any cut. [Lean](OrderedRankTwoSingleStart.lean) · [Audit](OrderedRankTwoSingleStart.audit.log)
- [Five states](ordered-shift-five-states.md) suffice for hard cuts in every fixed prime-modulus \(\mathsf{AC}^0[p]\), even with an \(\mathsf{AC}^0\) decoder, while four admit a cut with one decoder call. The supplied-instance synthesis problem is already SAT-hard at three states. [Lean](OrderedShiftSmallWidth.lean) · [Audit](OrderedShiftSmallWidth.audit.log)
- [Local majority barrier](ordered-singleton-majority-barrier.md) bounds state-address bits and, at one read per letter, clock bits. [Succinct tables](ordered-single-start-compact-majority-barrier.md) retain the obstruction for cell-access compilers. [Geometric schedule](ordered-singleton-geometric-majority.md) attains the state scale with two raw reads per letter. [Lean record and expectation bounds](OrderedSingletonRecords.lean) · [Audit](ordered-singleton-records-audit.log)

## Product defect and formula size

- [Product defect](ordered-shift-rank-defect.md) gives the exact two-versus-three defect threshold for constant-depth cuts with prime-modulus gates under saturated shifts. The upper bound handles arbitrary terminal predicates, and the lower reaches exponential rank at defect three. [Lean](OrderedShiftRankDefect.lean) · [Audit](OrderedShiftRankDefect.audit.log)
- [Formula size](ordered-five-state-formulas.md) gives a SAT-formula equivalence for the dense five-state model and transfers Andreev's nearly cubic lower bound to the narrower two-shift model with an \(\mathsf{AC}^0\) word decoder.
- [Threshold composition](krw-threshold-scope.md) specifies what restriction, formula counting and spectral sensitivity yield for a neighboring Desk question, and isolates the loss when an inner worst-case depth is replaced by an average.

- [Degree in the product defect](ordered-shift-defect-barrier.md) gives a uniform exact-count readout with top forbidden and a rational-degree obstruction to adaptive black-box reductions, including arbitrary terminal predicates. With one raw read per letter the empty-row probe has sharp state range \(0,\ldots,2B\) for length-\(B\) rows. [Lean zero-test equivalence](OrderedShiftDefectPenalty.lean) · [Audit](OrderedShiftDefectPenalty.audit.log)

## Forced probes with a nonconstant product

- [Two-sided certificates](ordered-rank-two-forced-probes.md) characterize supplied-instance forced probes as \(\mathsf{NP}\cap\mathsf{coNP}\) at four states and \(\mathsf{NP}^{\mathsf{PP}}\cap\mathsf{coNP}^{\mathsf{PP}}\) at binary widths. Pure saturated shifts and exact rank two suffice. The same certificate gives a sharp \(\Theta(m\log B)\) clock bound on a one-read forced empty-row probe. [Finite peak theorem](OrderedRankTwoProbeCertificates.lean) · [Affine covering bound](OrderedAffineClockCover.lean).

- [Two-read clock bound](ordered-rank-two-quadratic-clock.md) extends the exponential-prefix obstruction to quadratic local guards at rank at least two. Four-sample moment preservation bounds each prefix certificate, and a parity restriction controls the remaining start comparison. A two-read construction uses \(O(\log(B+2)+m\log\log(B+2))\) address bits. [Lean reflection identities](QuadraticMomentTrade.lean) · [Audit](QuadraticMomentTrade.audit.log)

- [Three-read clock bound](ordered-rank-two-cubic-clock.md) extends the exponential prefix obstruction to cubic local guards. A random mask gives an affine parallelogram among half the even observations of a four-dimensional cube, and parity still defeats the residual pair of tests. [Lean cubic moments and pairing](CubicMomentTrade.lean) · [Audit](CubicMomentTrade.audit.log)

- [Clock bounds for every fixed raw-read cap](ordered-rank-two-nof-clock.md) apply multiparty disjointness to the peak certificates. For \(d<B\) they give \(\Omega_d(\sqrt m)\) address bits in the appropriate window, independent of width. Reading a whole row allows a linear clock. The same proof bounds sound real polynomial threshold certificates on uniform nonempty tables at fixed width, and gives a clock tradeoff for unlimited reads omitting a column on each leaf. [Lean digit witness](DigitSignWitness.lean) · [Audit](digit-sign-audit.log)

## Linear bounds and near-full reads

- [Linear address lower bounds](ordered-clock-linear-nof.md) replace the square-root exponent by \(\Omega(m/4^{d+1})-O(d\log(m(d+1)))\) using balanced disjointness blocks. Both polarities have linear exponent for fixed \(d\), even with arbitrary cross-row reads and arbitrary width.
- [One unread bit](ordered-rank-two-near-full-reads.md) suffices for a clock with \(O(\log(m+1)+m/2^B)\) address bits and exact rank two. [A fixed number of unread bits](ordered-rank-two-fixed-missing-reads.md) gives the extension \(O_c(\log(m+1)+mB^{c-1}/2^B)\) using a short description of a binary linear code. [Lean edge identity](OddPathCylinder.lean)
- [One row per transition](row-additive-clock-bound.md) gives a matching lower bound at \(B=d+1\). A constant number of fixed completions eliminates the residual intersection in the prefix case.

## Balanced guard codes and threshold covers

- [Balanced guard construction](ordered-rank-two-balanced-guards.md) gives a uniformly addressable exact rank-two clock with \(B-c\) reads and \(O_c(\log(m+1)+mB^{(c-1)/2}/2^B)\) address bits for every fixed \(c\ge2\). At \(B=\lceil\log_2(m+1)\rceil\) the horizon is polynomial even with three unread bits. The new scale is sharp for zero certificates built from nonnegative row penalties maximized at zero, by a weighted parity moment argument. [Lean odd moments](OddPowerMomentGuard.lean) · [Lean guard support](BalancedGuardSupport.lean)
- [Threshold cover equivalence](threshold-cover-clock-converse.md) gives a clock from sound low-degree integer threshold covers with a horizon controlled by the coefficient norm. For \(d=O(\log(mB+1))\) the reverse suffix bound gives an equivalence at polynomial horizon in the nonuniform model. [Lean excursion](ThresholdPeakSchedule.lean)
- [Weighted guards](ordered-rank-two-weighted-guards.md) leave two bits unread with \(O(\log(m+1)+m\log(B+1)/2^B)\) address bits. A row-certificate lower bound within \(O(\log\log B)\) in the exponent allows arbitrary weights.
- [Symmetric scores and the phase bound](row-orbits-and-phase-obstruction.md) separate two cases of the unrestricted cross-row problem. The parity swap gives an \(m/2^B\) exponent for symmetric scores once it exceeds the logarithmic term. An independent-row Fourier phase test cannot give that exponent for all low-degree phases.

- [Sharp weighted guards with two unread bits](ordered-rank-two-anti-hadamard-guards.md) use Alon–Vũ matrices to reduce the numerator to \(\log B/\log\log B\). This matches the determinant lower bound for all nonnegative row-penalty catalogs, with arbitrary real weights, up to additive logarithmic address overhead.

## A growing number of unread bits and sharp signed row bounds

- [Growing unread budget](ordered-rank-two-growing-unread-guards.md) gives an exact-rank-two clock with polynomial horizon at \(B=\lceil\log_2(m+1)\rceil\) while leaving \(\lfloor\log_2 B/\log_2\log_2 B\rfloor\) bits unread per letter. Constrained counts, moment interpolation on swap neighborhoods, and balanced parity corrections keep the public decoder polynomial. [Lean interpolation](SmallSupportInterpolation.lean)
- [Truncation of signed row scores](row-additive-threshold-truncation.md) matches the two-unread-bit upper bound for all row-local clocks, for both polarities. It applies to arbitrary real row scores in the threshold formulation and to mixed-row scores with a large independent set of rows.
- [The balanced disjointness law](unique-special-row-density.md) admits explicit sound certificates with conditional yes mass \(L^{-\lfloor m/L\rfloor}\) for block length \(L=\Theta(4^B)\). [Zero-mask moments](zero-mask-moments.md) describe exact matching laws and show why matching scalar powers of a strict score alone fails, even for bounded integer scores. [Lean finite moment correction](ZeroMaskMomentTrade.lean)

## Coding bounds for mixed-row certificates

- [Product-law coding](row-coding.md) bounds zero certificates with nonnegative local terms even with dense row interaction graphs. With at most \(a\) rows per term it gives exponent \(m\log B/(a2^B\log\log B)\) for two unread bits. The factor \(a\) disappears if each erasure witness is gated by all its other rows. [Lean reveal inequality](FiniteRevealEntropy.lean)
- [Tree-decomposed scores](tree-decomposed-clock-certificates.md) apply the same bound to signed clock comparisons with separators touching at most \(B-c\) cells of each row. Min-sum residuals preserve row degree. The result covers exact zero tests and integer thresholds with an explicit budget overhead. Two-row monomials can still require large scope in every nonnegative decomposition.
- [Checksum support limits](affine-checksum-obstruction.md) bound affine supports and unions of checksum classes. A parity-pivot average of the logarithmic Sobolev inequality also rules out uniformly thin row fibers for general weighted low-degree scores.
- [Signed residual bounds](signed-interactions.md) control dense interactions by their erasure differences at an accepted point and their upper tails. [Scalar moment obstruction](scalar-product-obstruction.md) distinguishes raw Boolean constraints from abstract product-law examples accepted by a quadratic congruence test.

## Thresholds near full row degree

- [Integer histogram exchanges](degree-near-width-thresholds.md) give the exact single-threshold cutoff \(\binom{B-1}{B/2-1}\) for even row width and degree \(B-2\). For degree \(B-k-1\) the cutoff is \(\Theta_k(2^B/B^{k/2})\) for fixed \(k\), and exchanges inside symmetry blocks give a superpolynomial clock bound when \(k=3\) and \(m=2^B\). [Lean moment identity](IntegerHistogramTrade.lean)
- [Odd widths](odd-threshold-at-fractional-bound.md) admit mixed terms beyond the additive cutoff at integer \(\Gamma\). The exact single-threshold capacities at widths five and seven are five and seventeen, with [Lean checking the explicit cubic](OddFiveBitThreshold.lean) and [an exact rational checker for the degree-five obstruction](verify-seven-bit-moment-trade.py).
- [Restricted corners](odd-row-nof-corners.md) characterize sound number-on-the-forehead cylinder restrictions to odd rows. Affine restrictions have exact maximum density \(2^{-\lceil m/(B-1)\rceil}\), and low-degree equations obey a Chevalley–Warning constraint. [Lean](OddRowCylinder.lean)
- [Uniform erasure filters](uniform-mask-filter-barrier.md) have suppression exponent at most \(O(h^2/m+h/\sqrt m)\) at row width \(h\). [Lean mask average](MaskAveraging.lean)
- Bounded integer aggregate tests are controlled by [scalar endpoint constraints](bounded-equality-obstruction.md), [Steinitz and facet constraints for vector summaries](low-rank-aggregate-obstruction.md), [supporting affine scores for convex interactions](convex-aggregate-thresholds.md), and [equal-score sunflower trades](weighted-sunflower-trade.md).

## Support of arbitrary mixed threshold covers

- [Mixed support lower bound](mixed-threshold-support.md) charges a factor \(3^h\) in discrepancy for \(h\) monomials involving every active column. Summing separately over all active column sets forces superpolynomial raw monomial support when \(B=m\) and the cover is polynomial in \(mB\). [Lean finite transfer](HiddenPhaseExpansion.lean)
- [Clock read-cap tradeoff](clock-monomial-support-tradeoff.md) shows \(\log_2(T+2)+d\log_2 3\ge(\alpha/2-o(1))\log_2^2m\) at \(B=m^\alpha\), for arbitrary adaptive decoders and state widths in the safe rank-at-least-two model. In the suffix polarity the lower bound uses the suffix horizon. [Lean tree expansion](QueryTreeMonomialExpansion.lean)
- [Truncation obstruction](signed-truncation-discrepancy-barrier.md) gives a distribution-free barrier to dropping whole-column terms even for fixed sound scores. [Biased blocks](biased-disjointness-truncation.md) quantify why unequal biases cannot improve the known recurrence. [Fixed active sets](active-column-discrepancy-limit.md) give a limitation on the normalized discrepancy available on a single active-width restriction.
- [Additive summary separation](entropy-aggregate-separation.md) uses entropy and signed translations to bound arbitrary postprocessing of bounded integer sums, including some adaptive models. A single quartic sound threshold accepts the entire pair law that makes those summaries sparse. [Lean signed translations](AffineTradeTranslation.lean)
- [Sparse row law obstruction](sparse-law-truncation-obstruction.md) gives an explicit bounded-weight guard for sparse positive inputs. [Weighted low-span guards](weighted-span-guard-obstruction.md) must put substantial penalty on light words when their support dimension is close to its minimum. [Lean syndrome exchange](MinimalSyndromeExchange.lean)

## Linear read bounds and matching polynomial-horizon constructions

- [Monotone truncation on a random column embedding](linear-read-clock-bound.md) gives \(1\le T\binom{d}{k}/\binom{B}{k}+(T+1)4^k(1+H_{2T+1})^2\,2^{-w}\) with the binomial numerator capped at \(d=B\). This forces \(d=\Omega(B)\) at \(B=m^\alpha\) with polynomial horizon. It covers arbitrary adaptive reads in both polarities, with a suffix-only estimate when the probe is one on no-empty tables.
- [Exact rowwise restrictions](rowwise-mask-capacity.md) preserve the entire restricted cube and prove the same linear order for unbounded numeric outputs and affine threshold circuits with bounded-depth query gates. [Lean prefix replay and mask count](FixedCellContainment.lean)
- [Clipped translations](clipped-translation-clock-bound.md) extend the lower bound to input-dependent jumps and both clip endpoints, with an upper terminal forbidden interval and arbitrary state width. [Lean probe criterion](ClippedTranslationProbe.lean)
- [Erasure estimators](erasure-sampling-clocks.md) give polynomial-horizon two-shift clocks at every fixed fraction of the raw row width. [Lean integer aggregation](ApproximateEmptyCountGuard.lean) · [Single additive comparison lower bound](single-score-hypergeometric.md) · [Restriction constants](random-mask-constants.md)
- [One-hot surjectivity](surjective-clock-reads.md) requires \(d=\Omega(B-R)\) on \(R\times B\) matrices with polynomial column surplus, when the horizon is polynomial and the semantic promises hold on the one-hot domain. [Lean promise-preserving lift](SurjectivePairedLift.lean)

## Sharp horizon tradeoff and a rank-defect lower bound

- [Modular hash covers](modular-hash-clocks.md) give \(\log T_{\min}=\Theta(\log m\,(1+\log(m/d)))\) for square tables and \(C\log m\le d\le m\). The explicit decoder generates a rank-two clock with predetermined read positions. [Lean modular truncation](ModularHashComparison.lean) · [Grouped version below logarithmic read depth](grouped-modular-clocks.md)
- [Rank defect and horizon](rank-defect-horizon.md) give \(B^m\le(T+1)(\mathrm e JHd/m)^{2m}\), where \(H\) caps the defect on every table and \(J\le2\) accounts for the two polarities. The bound forces \(H=\Omega(m^{3/2}/d)\) at quasipolynomial horizon on square tables. [Finite spectra and the unrestricted-horizon construction](rank-defect-read-obstruction.md) · [Lean interpolation and row erasure](FiniteSpectrumRowErasure.lean)
- [One exact mixed score](uniform-mixed-exact.md) needs \(\exp(\Omega((m/d)\log m))\) local terms for \(d\ge A\sqrt{m\log m}\). This separates one exact score from a sound cover at \(d=\lfloor m^\beta\rfloor\) for every fixed \(1/2<\beta<1\). [Fixed-fraction exponent and limits of moment matching](mixed-single-score-likelihood.md) · [Lean transcript factorization](AdaptiveRowLikelihood.lean)
- [Arbitrary clipped translations](clipped-rank-defect-horizon.md) obey the same order for the optimum horizon and for the rank-defect lower bound. If \(F\le N-H\) or the probe satisfies \(H<a\le N-H\), the forced label reduces to one exact finite-spectrum comparison and \(2Hd\ge mB\) at every horizon. [Lean common-interval inequalities](ClippedDefectSpectrum.lean)

## Interior merges and succinct forced probes

- [Three nonexpansive letters give PSPACE-complete forced readout](nonexpansive-quantifier-clock.md), with shared graphs per input length and an arbitrarily high retained rank fraction. The recursive compiler translates by the child counts, applies a single plateau, then reverses the translations. [Lean threshold identity](OrderedTranslationThreshold.lean)
- [Polynomial absolute defect](succinct-bounded-defect.md) gives a promise-PP upper bound using GapP counts for both labels, and a two-shift FewP construction on a shared graph. [Interior probes and forbidden thresholds](interior-polynomial-loss-spp.md) admit an exact \(0/1\) gap representation in PromiseSPP.
- [A single fixed interior merge](nonexpansive-empty-row-clock.md) gives \(T=\Theta(m\lceil B/d\rceil)\) and \(H=O(m+\lceil B/d\rceil)\) on raw \(m\times B\) tables with \(1\le d\le B\). [Lean row scans](OrderedEmptyRowProbe.lean) · [Batched complete-row tests](interior-merge-clock-construction.md)
- [The correction cover](nonexpansive-read-horizon.md) restores the linear read bound at polynomial horizon for \(H\le m^\gamma\), fixed \(\gamma<1\), and \(N\ge5H\). [Sparse trajectory expansion](interior-sparse-degree.md) gives the separate interior bound \(mB\le dH(4H+5)\) for any horizon. [Lean correction trace](SparseCorrectionCover.lean)

## Cut size, unique search and synthesis

- [The defect-one shared graph](shared-witness-cut-cost.md) exposes the inverse comparison at every suffix address in a unique-witness block. For total relations the minimum cut size and comparison size differ by at most a constant. [Parallel masks](parallel-witness-probes.md) extract \(q\) bits with \(q\) cut copies and shared constants, and give an oracle query lower bound. The ordinary small-cut question for the unambiguous families is equivalent to \(\mathrm{UP}\subseteq\mathrm{P/poly}\).
- [Small-cut synthesis](unique-witness-cut-search.md) is equivalent to PromiseUniqueSAT search on the one-block family. Deterministic polynomial-time synthesis would imply \(\mathrm{NP}=\mathrm{RP}\) even with known linear cut size. Reflected address coding also gives a feasible monotone cut with an exponential monotone gate bound. [Lean window and recovery](UniqueWitnessWindow.lean)
- [One-NOT shallow decoders](shallow-defect-one-cuts.md) verify dual-rail gate transcripts and preserve absolute defect one. The cut has a logarithmic negation threshold on an explicit P family. An \(\mathrm{NC}^0\) permutation gives fixed-depth \(\mathrm{AC}^0[p]\) cut lower bounds through its inverse, with constant midpoint decisions. [Lean verifier identity](OneNegationVerifier.lean)
- [Residual quantified truth](nonexpansive-qbf-cut-cost.md) bounds an entire cut by \(2r+2\) parallel queries for \(r\) quantifiers. [Direct diagonalization](ordered-cut-diagonal-size.md) forces more than \(s-2\) gates on \(O(\log s)\) free pins with decoder size \(O(s\log s)\).
- [Absolute-defect advice](absolute-defect-cut-advice.md) represents the full canonical cut by bounded GapP sums and a record of the first losses. [Few relevant clock bits](ordered-cut-sparse-clock-compiler.md) permit uniform sparse composition, giving a polynomial compiler when only \(O(\log D)\) fixed time bits are read and absolute defect is polynomial in \(D\). [Lean flat-edge composition](OrderedSparseComposition.lean)

## Cut synthesis with arbitrary witness multiplicity

- [The three-state cap clock](cap-cut-synthesis-and-validation.md) yields a witness from every coherent cut in \(q\) adaptive evaluations and has linear-size cuts whenever the verifier accepts any candidate. Deterministic polynomial-time synthesis on those safe clocks is equivalent to \(P=NP\). The extraction round tradeoff is exact. [Lean drop search](UniqueWitnessWindow.lean)
- On always-safe rank-two clocks, [cut verification and size minimization](cap-cut-synthesis-and-validation.md#verification-is-conp-complete-even-on-always-safe-clocks) have distinct lower bounds. A proposed monotone two-gate cut is valid exactly on unsatisfiable instances. A broader gap rules out \(D^{1-\epsilon}\)-approximation in polynomial time unless \(P=NP\), even with a supplied feasible cut. [Lean local check](CapCutValidation.lean)
- [Defect-one forcing](rank-one-forced-many-witnesses.md) gives the sharp bound \(M\le2d\) for either polarity of OR with independent flags and an upper forbidden interval. Every forced label has deterministic raw query complexity \(O(d^3)\). An interior forbidden singleton gives an always-safe forced SAT readout at defect two with formula bits supplied to the common decoder. [Lean trajectory sum](OrderedRankOneCore.lean)
- [Shared scan limits](two-anchor-reset-bounds.md) bound a two-anchor reset even with repeated reads. In a serial one-scan layout with \(M>2H+1\) candidates per block and no reads of later rows before their scan, each block can force an additional rank loss. Thus a word of defect \(H\) can have at most \(H\) such blocks, including when they have no reset requirement. [Lean spacing bound](SharedDropScanBound.lean) · [Finite reset example](AmbiguousResetThree.lean)
- [Minimum cut size with a variable budget](cap-cut-synthesis-and-validation.md#the-size-decision-problem-is-complete-at-the-second-level) is \(\Sigma_2^{\mathsf P}\)-complete on always-safe rank-two cap clocks, even with a feasible cut supplied. The cut's first address field chooses the existential assignment. A universal field ignored by a small cut can be changed to any counterexample, so the gap is preserved with a one-NOT decoder. [Lean drop and field substitution](CapCutValidation.lean)

## Shared Gray clocks with arbitrary witnesses

- [The shared Gray word](shared-gray-shift-cuts.md) uses one common good seed, all data inputs and witness prefixes, and four states with product rank three. Every cut gives prefix existence and the entire trajectory. The same transfer uses just two saturated shifts on five states at exact rank two. Both ordinary polynomial-size cut bounds are equivalent to \(\mathsf{NP}\subseteq\mathsf{P/poly}\). [Lean Gray grouping](SharedGrayShiftGuard.lean) · [Lean five-state height readout](FiveStateShiftProbe.lean)
- [Decoder and seed bounds](gray-clock-compilation.md) give a constant-depth one-NOT three-letter decoder, a deterministic seed search upper bound and a counterexample to universal fixed short lists of priority partitions. Any cut of size \(g\) for a formula with total satisfiable extensions yields a sparse triple-cover selector of size \(qg+2+6(v+\ell)\). Pigeonhole certificates supply a total family with arbitrary witness multiplicity.
- [Rank-loss advice](rank-advice-witness-obstruction.md) limits witness extraction by any one rank-bounded cut on independent rows, with adaptive probes, repeated and interleaved reads, and rank promised only on nonempty rows. The Markov count extends to compact raw verifiers. For interior starts an advice-free bound is independent of the horizon. [Lean verified-path polynomial](VerifiedQueryPolynomial.lean)
- [Fixed-address query complexity](fixed-address-tseitin-cuts.md) has orders \(1,\log(T+1),T\) for one, two and three whole-letter reads at defect one. The three-read lower bound follows from a fixed probe separating the sides of a cubic bipartite Tseitin contradiction. [Lean separator](DisjointCheckSeparator.lean) · [Lean coherent upper bound](RankOneTrackCut.lean)

## A span bound for each quantifier block

- [Quantified Gray shift words](quantified-gray-shift-cuts.md) retain nested Boolean products at the same virtual level. For \(r\) quantifier blocks, a good common seed gives span \(r\) and exact rank two on \(r+2\) states with identity, or span \(2r+1\) using pure shifts on \(2r+3\) states. Every cut reads the quantified truth, and adaptive probes solve \(\Delta_{r+1}^{\mathsf P}\) computations on one shared graph. At rank two on four states, a cut yields a circuit for range avoidance. [Lean signed tiles](ReversedSignedTile.lean) · [Lean forced trajectory](BoundedShiftTracks.lean)
- [Fixed-span readout](fixed-span-shift-readout.md) gives uniform \(\Delta_{H+1}^{\mathsf P}\) evaluation at span \(H\), including binary state bounds. Pure shifts halve the index by pairing letters, and a common graph with one parity bit of advice improves the even-span bound further. [Lean crossing decomposition](OrderedUnitCrossing.lean)
- [Address and locality bounds](quantified-gray-address-obstruction.md) count the possible coefficients of one reader. On singleton-or-empty rows, even exact signed total \(1\{\forall i\,\exists j\,X_{ij}\}\) entails \(T\,2^{m-1}\binom dm\ge B^m\). The proof gives sharp fixed-bucket bounds at corresponding locality and a randomized extension when all seed outputs stay Boolean. [Lean transcript reconstruction](LocalReadTranscript.lean)

## Adaptive raw-read limits for shared low-defect cuts

- [Shared cut lower bound](shared-cut-motion-obstruction.md) applies to arbitrary adaptive cut probes and arbitrary taboo sets. The forward cut of a low-defect word depends on bounded local scores and at most \(H\) units of correction. Low-degree integer scores have small reading trees, and a direct-product count charges the common advice against the number of independently addressed rows. The result includes bounded error, a compact sparse promise and an oracle separation. [Lean drift and variation](SharedCutMotion.lean)
- [Single-instance top taboo](adaptive-clipped-oracle-obstruction.md) rules out even adaptive querying of many clipped-translation words on one raw OR, with a linear exact tradeoff in defect, decoder locality and probe count. An interior taboo gives a concrete counterexample to extending this result to individually chosen graphs without the upper-interval condition. [Lean switch cut](ClippedSwitchCut.lean)
- [Seed robustness and range avoidance](robust-seed-boundary.md) distinguish an all-tapes rank guarantee from safety alone. A fixed list of bucket partitions can fail on a single injective stretching circuit, even though half its outputs are missing. [Lean peeling bound](PortfolioPeeling.lean)
- [Complementary peak certificates](paired-peaks-forced-cuts.md) treat the per-input bounded-span model, including a polynomial-span counting upper bound and an exact zero-height span-one characterization.

## Arbitrary terminal sets at an exact prescribed rank

- [Exact-rank forced probes](exact-rank-forced-window.md) give an \(\mathsf{NP}^{\mathsf{SPP}}\cap\mathsf{coNP}^{\mathsf{SPP}}\) upper bound for per-input clipped-translation words with polynomial absolute defect known exactly. Two window endpoints certify the full intersection. One side of the probe then proves the forced label, including for arbitrary terminal taboo sets. Four pure-shift states of exact rank two give precisely \(\mathsf{NP}\cap\mathsf{coNP}\). [Lean endpoint rule](ForcedEndWindow.lean)

## Affine flags and seedless shared cuts

- [Affine flags](affine-flag-address.md) give a deterministic word of band one for an empty or affine support specified by membership. Each slot needs at most \(q+1\) calls and \(q(q+1)/2+O(q)\) address bits. Möbius inversion and interpolation give \(d\ge q+1\) and \(T3^d\ge\prod_{j=1}^q(2^j-1)\) for exact signed readout. [Lean interpolation](AffineFlagInterpolation.lean)
- [Other cone constructions](opaque-coset-gray-cuts.md) give deterministic shared graphs for general graph isomorphism and pinned Horn CNF. No isomorphism or automorphism group is supplied. Parallel Horn probes select the least model and feed SparsePinnedTriples on every total pin family. [Lean Gray parity](GrayCone.lean)
- [Oblivious advice](shared-span-two-oblivious-advice.md) exactly characterizes adaptive use of one common pure-shift graph of span two. Arbitrary cuts give \(\mathsf{YP}^*\), while the canonical backward cut gives \(\mathsf P/\mathsf{OptP}\). The distinction separates relative to an oracle even on singleton-or-empty witness rows. [Lean equal-pair cut](ObliviousPairCut.lean)

## Canonical cuts for bounded affine unions

- [Canonicalizing bounded affine unions](affine-union-gray-cuts.md) uses a small quotient for each maximal candidate and a branch of linear equation checks for complete coverage. The theorem gives a deterministic common four-state rank-three word for any fixed component cap, with no actual components supplied to its indexed decoder. [Lean affine cover lemma](AffineCoverCodimension.lean) · [Lean feature rank](UnionFeatureRank.lean)
- [Whole-support readout and the chain boundary](affine-union-readout.md) use explicit affine-flat hitting lists to obtain \(O_k(q)\) raw calls per slot. Every cut recovers a canonical union and gives exact counts. The maximum chain length is \(\sum_{i\le k}\binom qi\), and full apex-toggle enumeration needs at least \(\binom q{k+1}\) address bits. [Lean cap and closure](ConeCapSum.lean)
- [Tagged locality and horizon lower bounds](affine-union-mass-obstruction.md) give linear locality and quadratic address lower bounds for any exact signed word at fixed \(k\), and a quantitative extension to adaptive robust top-forbidden cut queries. [Lean coefficient mass](TaggedDegreeMass.lean)

## Quadratic addresses for two opaque affine components

- [The two-component compiler](two-affine-quadratic-clock.md) gives the optimal \(O(q^2)\) address order at \(O(q)\) nonadaptive locality. Three negative shifts isolate one actual component once the proposed positive cover passes containment. A conditional signed tile checks its extension and a fixed-puncture residual. A [bounded-period flag word](constant-codimension-fallback.md) handles the other shapes. Every shared cut still recovers the canonical support. [Lean isolation](AffineThreeShiftMask.lean) · [Lean masking](GuardedSignedWord.lean) · [Lean punctures](PuncturedAffineFlags.lean)
- [The feature-span inverse](affine-union-feature-inverse.md) recovers any fixed-\(k\) affine union from the actual point generators of its degree-\(k\) span. Explicit flag enumeration gets \(O_k(q^{k+1})\) addresses, matching its own worst-case order. [Slice transfer in Lean](AffineUnionSliceRecovery.lean)
- [Opaque affine holes](opaque-punctured-affine-flags.md) also admit quadratic addresses for any fixed number of holes. The decoder amortizes adaptive flag tests by enlarging a bounded shift space only after an all-negative coset. [Quotient growth in Lean](OpaqueHoleRecovery.lean) · [Half-density three-sum lemma](DenseTripleSum.lean)
- [Separated affine components](separated-affine-union-exact-match.md) give quadratic addresses for any fixed number of pairwise separated arms and a matching order lower bound on prefix probes.

## Quadratic addresses for arbitrary fixed affine-union size

- [The fixed-component compiler](bounded-affine-union-optimal-clock.md) gives \(O_{k,h}(q^2)\) address bits and \(O_{k,h}(q)\) nonadaptive raw reads for any fixed number of opaque affine pieces and explicit affine holes. Intersections of translations can increase the number of pieces, but both recursive calls strictly lower the closure of active direction types. [Lean descent](OrbitTypeDescent.lean) · [Lean gap lemma](AffineGapFlat.lean)
- [The reordered apex traversal](arbitrary-property-apex-order.md) gives one forced label for any polynomial-time property of the canonical support, with the same unit band. [Lean signed pairs](ReorderedApexPairs.lean)
- [The four-to-six orbit example](affine-orbit-saturation.md) rules out induction on the number of displayed affine pieces.
- [Ordinary cut complexity](affine-witness-cut-complexity.md) relates full cuts to affine-slice decision, recovers the support by smart promise-UniqueSAT queries, and gives explicit bounded-ambiguity applications and lower bounds when the component count grows.
- [Affine support and bounded ambiguity](affine-oracle-ambiguity-barrier.md) give a raw-query tradeoff and a relative separation from polynomially bounded accepting counts.

## An adaptive bounded-ambiguity oracle barrier

- [Adaptive oracle separation](affine-adaptive-few-oracle.md) gives one affine-slice oracle whose nonemptiness language is in relativized NP and SPP and outside randomized polynomial time with adaptive access to any fixed relativized Few language. The proof freezes the accepting-count test on the first differing inner query, even if that query never occurs on the final affine slice.

## Sparse witnesses in one affine support

- [Sparse-witness affine span](sparse-witness-affine-span.md) gives a membership decoder for the binary syndrome span of an opaque \(s\)-sparse witness set, with arity \(sq+1\), at most \(s\) nonadaptive source queries, and dimension exactly the witness count. Taking a parity-one slice gives the relativizing inclusion \(\mathsf{FewP}\subseteq\mathcal A_1\). [Lean power sums](SparsePowerMoments.lean)
- [Fixed-cardinality stability](fixed-cardinality-affine-barrier.md) counts deleted points to bound semantic changes after disjoint raw flips, even with unrestricted output arity. It gives a matching-order local-read lower bound for lossless sparse encodings. [Lean incidence count](AffineDeletionCounting.lean)
- [Adaptive query-degree bounds](affine-support-query-degree.md) handle arbitrary semantic properties and geometry promised only on reached queries. [Exact cardinality](smart-cardinality-interpolation.md) gives a sharper charge for a short count window. [Nonempty affine rank](nonempty-rank-and-sat.md) gives the ordinary-circuit transfer from UniqueSAT, with a quantitative approximation gap.

## Opaque affine unions and bounded-rank-defect cuts

- [Exact degree seven](degree-seven-affine-detector.md) gives the sharp characteristic-three degree for opaque unions of two affine spaces and a three-state full-rank cyclic forced readout. [Every odd prime](odd-affine-plane-detector.md) gives an explicit degree bound via a plane statistic.
- [Three opaque components](three-affine-modular-nonemptiness.md) admit an arity-independent exact degree bound at a fixed large odd prime. Maximal flats supply a fixed point in every nonempty bounded union under sufficiently large prime-order actions. [Lean block-count reduction](ModularAffineBlocks.lean)
- [Growing-width rank-defect cuts](high-rank-cut-depth.md) compute canonical labels in depth linear in the defect on explicit transition tables, with an absolute polynomial size exponent. This yields an arbitrary ordered-update obstruction to a modular raw-oracle probe at bounded defect.
- [Linear verifier circuits](linear-witness-cut-circuit-bounds.md) give restricted circuit lower bounds, including a near-logarithmic NOT budget, in an explicit common four-state rank-three family with an ordinary parallel upper bound. [Ordinary cuts and coordinate pins](syntax-pin-and-ordinary-cuts.md) identify tractable syntactic interfaces and prove a conditional ordinary lower bound from almost-regular one-wayness.
- [Recognizing an affine cover](affine-cover-or-obstruction.md) is coNP-complete at every fixed positive component count, with polynomial-size obstructions. [A dimension-19 obstruction](two-affine-forbidden-restrictions.md) suffices for the unpunctured two-component case. [Exact locality of one opaque affine component](affine-mod-three-locality.md) and [sparse width versus locality](sparse-dimension-width.md) give output-arity-independent or quantitative bounds for different source promises.

## Finite affine obstructions and growing rank defect

- [Forbidden affine restrictions](fixed-k-affine-forbidden-restrictions.md) give a dimension bound for every fixed number of hidden components and public affine holes. [Two-component optimum](two-affine-small-obstructions.md) reduces the bound to four with a reproducible finite enumeration. [Lean maximum-flat count](AffineMaximalFlats.lean) bounds the number of largest affine subspaces over every finite field.
- [Four-component modular boundary](four-affine-modular-boundary.md) gives an unlabelled nilpotent family with no bounded model preserving all modular pattern counts, despite simple nonemptiness tests on the family. A bounded one-sided pair gap restores modular compression by the finite-type nested quiver.
- [Quadratic feature-span obstruction](quadratic-span-membership-obstruction.md) uses an orthogonal frame and a transitive symplectic action to force exponentially many raw queries over two opaque arms, including for the affine parity slice. [Local testing of feature spans](veronese-span-membership-obstruction.md) gives polynomial nonadaptive access on one affine component and an exponential barrier for two, at every fixed feature degree.
- [Growing defect for modular probes](modular-ordered-rank-defect.md) gives an ordered lower bound of \(\Omega(\log N/\log\log N)\) and an upper bound of \(O(\log N)\) at polynomial horizon and width. [Average-case ordinary cut hardness](average-case-cut-hardness.md) forces a canonical witness character under almost-regular one-wayness.
- [Ordered branching-program width](ordered-width-and-defect.md) gives a constant-factor width-defect correspondence and sharp bounds for read-once parity scans.

## Polynomial width at bounded read multiplicity

- [Influence of ordered sweeps](ordered-mod-bounded-occurrence.md) removes the identity-on-zero condition and proves a polynomial width and rank-defect lower bound at bounded read multiplicity, plus a parity correlation bound. [Lean orthogonality](SuffixMartingale.lean)

## Relativized cut hardness and local transition models

- [Relativized cut hardness](relativized-succinct-parity-cuts.md) gives, for every uniformly specified diverging defect budget in the theorem, an NP-collapsing oracle with rank-two safe graphs whose forced labels resist polynomial-size oracle circuits even on a uniform probe. [Quantitative size bound](oracle-cut-size-appendix.md) · [Quantified force compiler](ordered-quantified-probes.md)
- [Shared raw input for nonexpansive cuts](shared-parity-advice-barrier.md) forces exponential address length on a family with a linear address under arbitrary nondecreasing updates. The degree bound controls all shared advice, including incorrect advice.
- [Inverse threshold locality](ordered-threshold-locality.md) gives \(k^2\) raw queries from depth-\(k\) individual threshold tests and preserves total defect under reversal. [Lean](OrderedThresholdDual.lean) · [Axiom audit](ordered-threshold-dual-audit.log)
- [Adaptive bounded-read reductions](multibit-ordered-restrictions.md) restrict decision-tree transitions to unary letters. [Lean](BaselineProbeRestriction.lean) · [Axiom audit](baseline-probe-restriction-audit.log) · [Ordered collision bounds](ordered-collision-restrictions.md)
- [Synchronous state-adaptive read-once parity](synchronous-state-adaptive-parity.md) needs width \(N+1\), even when the current state chooses which unseen bit to read.

## Sharp adaptive read-once and algebraic degree bounds

- [Adaptive read-once parity](asynchronous-state-adaptive-parity.md) requires width \(1+\lceil N/B\rceil\) for an arbitrary state-dependent depth-\(B\) transition tree, including variable-length paths and asynchronous skips. The forced-cut defect bound is sharp. [Lean cylinder parity](ProbeCylinderFlip.lean) · [Lean single-read restoration](AsynchronousParityCredit.lean)
- [Binary state arithmetic](binary-state-degree-defect.md) proves sharp loss of at least \(2^{s-d}\) image states for nonidentity degree-\(d\) ordered maps on the full \(s\)-bit chain over every field. With joint clock/state degree the same bound holds for average loss on every active clock subcube. [Lean threshold coefficient](BinaryThresholdCoefficient.lean)
- [Low-output-bit arithmetization](arithmetized-ordered-cuts.md) gives cut compilers in characteristic zero, for affine low bits over \(\mathbb F_2\) and for quadratic low bits with nonexpansive letters and rank-loss advice. It also gives a degree bound for a numerical field coordinate as the state. [Lean numerical degree](OrderedPolynomialDegree.lean)

## State-local queries with unrestricted rereads

- [Parity and nonexpansive rereads](nonexpansive-state-local-parity.md) gives \(N\le H(4H+6)B\) for arbitrary horizons, probe positions, terminal masks and depth-\(B\) state-specific query trees. An extremal correction certificate fixes the terminal state.

## State degree and repeated parity scans

- [Affine state transitions](affine-ordered-cut-checkpoints.md) give at most one suffix-product change per state bit and polynomial-size cuts, while forced labels on supplied graphs are \(\Delta_2^{\mathsf P}\)-complete. [Checked pivots](OrderedAffinePivot.lean)
- [Quadratic state transitions](quadratic-state-ordered-pspace.md) simulate any logical ordered map by moves on thermometer codes and give PSPACE-complete forced labels. [Checked local order](QuadraticOrderedBlock.lean)
- [Fixed joint degree](fixed-degree-shared-ordered-cuts.md) gives one graph per length for \(\Delta_2^{\mathsf P}\)-complete labels at degree eight, with varying probe state and exponential defect. [Rank of products](binary-degree-product-loss.md) gives degree-six words with many unit losses and degree-seven exact rank hardness.
- [Recursive parity rounding](ordered-parity-repeated-rounding.md) computes parity with width \(O(2^q\lceil N^{1/(q+1)}\rceil)\) when each bit is read \(2^q\) times. Already two reads suffice for exact square-root width and forced defect. [Checked rounding](ParityRoundingWord.lean)
- [Synchronous parity prediction](ordered-parity-average-case.md) has sharp square-root approximate width. [Nonexpansive correlation](nonexpansive-rank-parity-influence.md) uses a first-divergence influence bound for arbitrary rereads. [Interior nonexpansive lower bound](nonexpansive-parity-rereads.md) strengthens exact unary forced parity to \(\Omega(\sqrt{N\log N})\).

## Quadratic binary-chain lifts and threshold read-twice parity

- [One-scratch quadratic lift](quadratic-binary-chain-lift.md) implements all ordered logical letters on a chain at most four times as wide, with exact rank transfer and a succinct decoder. Polynomial-width state-degree-two words already give PSPACE-hard forced labels and rank thresholds. [Lean local steps](OrderedScratchBlock.lean)
- [Joint clock degree](joint-degree-clock-rigidity.md) explains why quadratic state moves cannot be switched against identity padding at joint degree two. Affine high rows and a fixed number of nonlinear low bits give a fixed polynomial-hierarchy upper bound. [Lean mixed differences](ClockStateMixedDifference.lean)
- [Single-threshold read-twice parity](ordered-threshold-parity-read-twice.md) requires linear width exactly and square-root width for fixed positive prediction advantage. A reversed adjoint prefix makes the approximate example safe on every input. [Lean prefix safety](AdjointPrefixCut.lean)

## Fixed joint degree at polynomial physical width

- [Binary periodic carries](joint-degree-pspace-binary.md) put PSPACE-complete forced labels at joint degree eleven and rank thresholds at degree fourteen over \(\mathbb F_2\), with polynomial physical width. The raw clock never needs a selector for a specific bit position or an individual challenge. [Lean](PeriodicBinaryCarry.lean)
- [Thermometer sweeps](joint-degree-pspace-sweeps.md) give a shorter independent joint-degree compiler with exponential physical width. [Guarded operations](OrderedSweepGuards.lean)
- [Rank and select for quadratic letters](quadratic-carry-rank-select.md) gives a polynomial-time suffix-safe cut at the maximal nonidentity rank \(3W/4\) for nontrivial joint-degree-two words. Constant slack \(K\) gives a fixed polynomial-hierarchy upper bound. [Quadratic iteration](quadratic-state-iteration.md) gives an independent \(O(s^2)\) convergence bound for repeated letters.
- [Prime-radix clock sketches](ternary-clock-cut-compiler.md) give deterministic cut compilers at joint degree at most \(p-1\) in radix \(p\), and at degree three in radix three, with polynomial defect. [Lean](FiniteFieldClock.lean)

## Rank at degree two and SAT at degrees three and four

- [The square of one ordered quadratic map](quadratic-square-rank.md) already has \(\#\mathsf P\)-complete exact rank and a \(\mathsf{PP}\)-complete rank threshold. This holds over every field and for each fixed exponent at least two. The rank of a single letter and any queried trajectory of the repeated letter take polynomial time. [Lean cardinality identity](OrderedSquareRank.lean)
- [An independent ordered copy construction](quadratic-copy-rank-hardness.md) has rank \(2^h+\#\mathrm{SAT}(\varphi)\) and each fixed assignment fiber is affine. [Lean phase separation](CopyPhaseSeparation.lean)
- [Cubic SAT cuts](cubic-ordered-sat.md) use an ordered eight-state update and one graph per input length by placing the instance in the preserved high state prefix. Eight states also suffice for the uniform reduction with one graph per instance.
- [Quartic SAT cuts at constant width](shared-degree-four.md) use a single shared graph on sixteen ordered states, with the pin entirely in the clock. Every coherent cut computes SAT at the designated pin projection. [Lean](LowDegreeOrderedCut.lean)

## Local collisions and general cuts at joint degree two
- [Local two-letter collisions](ordered-sliding-collision.md) are \(\mathsf{NP}\)-complete to locate and \(\#\mathsf P\)-complete to count on binary chains of exponential width. One letter is polynomial-time at every width, and every fixed window is polynomial-time at polynomial width. [Lean](OrderedTwoStepCollision.lean)
- [Four-state quadratic words](quadratic-four-state-cut.md) have an unconditional polynomial-time suffix trajectory and cut algorithm, at arbitrary rank. A half-rank promise also gives a compiler on wider chains with a small affine profile. [Lean](FourStateQuadratic.lean)
- [Symmetric forced labels](quadratic-symmetric-forced-cuts.md) use one repeated joint-degree-two letter with linear horizon. Parity gives unconditional bounded-depth cut lower bounds even though each transition is a small constant-depth circuit. [Lean](SymmetricCutReadout.lean)
- [A sixteen-state alternating processor](joint2-alternating-processor.md) recognizes alternating binary colors with a quadratic time-only signal and constant state Hessian. [Quadratic block elimination](quadratic-block-elimination.md) rules out hardness by bounded Boolean combinations of affine systems and quadratic tests at fixed alternation. [Sticky flag constraint](quadratic-sticky-barrier.md)
- [Rectangular influence](ordered-rectangular-influence.md) limits how many freshly written low bits an ordered register can consume. At bounded degree and polynomial persistent width, a fixed upper update admits a polynomial-time full cut compiler. Gray carries give an explicit two-tap NAE-3SAT adjacency test that this architecture cannot directly process.

### Fixed quadratic upper updates at exponential width

A [two-change comparison](rectangular-two-changes.md) sharpens the fixed rectangular upper
update result to exponential state width and arbitrary rank. The upper register on \(s\)
bits changes strictly at most \(4s(s+1)\) times. Fixed-degree clock polynomials determine
the fresh scratch, and bounded-degree interval tests skip each waiting stretch.
[Lean](RectangularTwoChanges.lean)

## Formula readout and ordered multicolor barriers
- [Formula readout](quadratic-formula-forced-cuts.md) forces every \(\mathsf{NC}^1\) function in a single probe of one repeated ordered quadratic transition. The Andreev lower bound applies to cut formulas in the number of unfixed inputs. [Lean](FormulaCursorMark.lean) · [Replay](check-formula-cursor.py)
- [Ordered color width](ordered-color-width.md) is exponential for rejecting equal neighbors or equal disjoint pairs on at least three unrestricted colors. This holds even for arbitrary position-dependent monotone transitions. [Lean](OrderedColorCounting.lean)
- [The serialized OR of two binary inequalities](serialized-pair-or-width.md) instead needs only linear ordered width in the number of blocks. The lower bound still rules out a fixed finite monitor.
- [Binary affine scans](affine-binary-candidate-aggregation.md) count qualifying candidates for arbitrary two-letter ordered dynamics at fixed width. [Vector shift compatibility](rank-stable-affine-shifts.md) separates a pointwise ordered architecture from an abstract four-letter hard instance. [Fresh high offsets](fresh-high-offset.md) give bounded forgetting when two or more fresh high bits feed a fixed quadratic ordered register.

## Static quadratic circuit pipelines and correlated clocks
- [Static circuit pipelines](static-quadratic-circuit-pipeline.md) realize every \(\mathsf{P/poly}\) family at forced probes with one repeated ordered quadratic letter and width-three CNF starts. Named trajectory evaluation is \(\mathsf P\)-complete even at product rank one, and promised forced evaluation is \(\mathsf P\)-complete at rank two with nonempty starts. The construction transfers exponential lower bounds to pin-positive cuts, including for 3Xor-Sat at polylogarithmic horizon. [Lean](QuadraticPacketOrder.lean)
- [Quadratic binary clocks avoiding \(00\)](quadratic-no-double-zero.md) have at most four affine perturbations per fixed quadratic part on a full cube. Polar rank greater than two rules out every perturbation. Counting candidates under any adjacent-pair constraint is polynomial-time on an arbitrary binary interval. [Lean](QuadraticCarryHyperplane.lean)
- [Local motifs](parametric-quadratic-motif-avoidance.md) of logarithmic maximum length can be avoided and counted in a full scalar quadratic clock cube by affine carry analysis. [Four-state products](binary-quadratic-four-state-product.md) admit polynomial suffix evaluation for two arbitrary ordered letters and a scalar quadratic clock, giving the constant-mask eight-state case by rank quotient. [Lean](ClockExtremalSupport.lean)
- [Time-varying fresh high bits](time-varying-fresh-high.md) admit uniform polynomial-time cuts at joint degree two, even at exponential physical width and horizon. Active inverse thresholds evolve by affine forcing and a weighted binary convolution finds mismatches. [Fixed update](one-fresh-high-compiler.md) · [Exponential affine-feedback example](quadratic-inverse-lfsr.md)

## Trace-free starts and interior clock overwrites
- [Trace-free starts](simple-start-quadratic-circuits.md) force arbitrary circuit values under one static joint-degree-two ordered transition, a fixed low start, and horizon \(9D+11\). Constant-size injective cleanup replaces each gate by fixed scratch on valid packets. [Lean](SimpleStartEraser.lean)
- [Scattered overwrites](scattered-fresh-thresholds.md) have a polynomial-time compiler for fixed ordered quadratic updates, with no width or rank promise. Time-varying words reduce to a fresh-low coarse prefix. [Lean](ScatteredThreshold.lean)
- [Four persistent states with a fresh low bit](coarse-four-fresh-low.md) admit a time-varying joint-degree-two compiler from a four-letter classification and a shifted maximal-run algorithm. Coupled with the fine-phase inverse compiler this solves interior and scattered overwrites with at most two persistent bits above the highest refreshed position. [Lean](CoarseFourLetters.lean)
- [Active low refresh](active-fresh-low-structure.md) leaves at most one changing control bit above a shift/reset register. [Separated image clocks](separated-image-clock.md) give periodic threshold evaluation and a contiguous-block compiler of bounded degree at polynomial width. [Large clock polar rank](top-clock-polar-rank.md) forces state independence of the highest row on full valid clock cubes.

### Time-varying identity quotient at exponential width

The [rounded inverse compiler](identity-shift-rounded-inverse.md) handles the active
fresh-low regime with invariant high quotient and time-varying affine activity bit.
Two maximal-run searches detect absorption of the inverse threshold without
enumerating the binary horizon.

### Five-state compression of the active overwrite

The [active overwrite compiler](active-overwrite-five-thresholds.md) retains
five inverse thresholds per checkpoint and gives a uniform
\(\Delta_4^{\mathsf P}\) bound at exponential width and horizon.
[Lean](ActiveOverwriteInverse.lean) checks the inverse and rounded halving.
There is a [polynomial algorithm at the short and long clock scales](beta-zero-long-short.md).
In the [middle scale](beta-zero-medium-many-renewals.md), adjacent thresholds can
have different reset histories through exponentially many runs.

### Clock-only offsets at exponential width and horizon

A fixed quadratic kernel with clock-only output XOR offsets admits
[a polynomial trajectory and cut evaluator](clock-offset-quadratic-compiler.md)
at binary horizon with no rank promise. Arbitrary mixed dynamics below the
second changing pure offset preserve the bound.
[Lean](ClockOffsetOrder.lean) checks the first-difference restriction and shift delay.
The [equal-width alternating overwrite](overwrite-alternating-equal-width.md)
also admits a P algorithm even with exponentially many resets.

### Active overwrite with logarithmic clock polar rank

For the active overwrite, [logarithmic polar rank of the fresh clock](overwrite-low-polar-clock.md)
suffices for a uniform polynomial algorithm. An affine clock sketch generates
a polynomial-size straight-line word of block labels. A finite carry-and-reset
transducer evaluates this word even when the inverse visits the midpoint exponentially often.

### Polynomial triangular words and the contiguous quadratic active block

An affine retention guard [synchronizes a range of resets](triangular-synchronized-resets.md).
Its controlling prefix has at most two insertion depths per binary clock cube.
A local template test therefore gives a [polynomial-time evaluator](triangular-two-gap-compiler.md)
for every ordered joint-quadratic triangular word.
[Lean](OrderedRetainingBlock.lean) checks the ordered injection, saturation, and template equivalence.

The rows that read below their position form a [contiguous active block](contiguous-active-block.md).
Its [closed core with feedback](closed-active-core-compilers.md) has several
polynomial-time regimes, while a mixed AND/OR top has
[three possible guards](mixed-sticky-active-ladder.md).
For active overwrite with quadratic fresh clock,
[macro-letter search](beta-zero-delta-three.md) removes the first oracle from
the five-state compression and gives a \(\Delta_3^{\mathsf P}\) bound.

### Closed feedback and full trajectories at low clock rank

A closed active block has [six affine clock channels and one quadratic channel](feedback-clock-channels.md),
and an aligned short product has a linear-size image. Under logarithmic polar rank,
the resulting labelled blocks give a [polynomial-time evaluator of the full word](low-polar-full-decoder.md),
including its triangular tail. [Lean](ActiveBlockCover.lean) checks the image cover bound.

For arbitrary clock rank the [short-run compiler](variable-short-active-core.md)
uses an exact ordinal reset schedule. On the long-run side, the
[identity quotient](medium-identity-feedback-core.md) and the
[independent overwrite](long-beta-zero-feedback.md) have polynomial compilers.
The [deep-tail lemma](deep-active-tail-synchronization.md) lifts these endpoint results
to full trajectories when the payload after the activity bit has at least two bits.
The [adjacent endpoint example](sticky-ladder-variable-short-runs.md) shows exactly
where the short-run scheduling argument can fail.

### Identity feedback with mixed short and long runs

The [mixed singleton and double-run compiler](medium-identity-short-singletons.md)
handles identity feedback when the singleton is strictly shorter than the queue
and the double leaves enough room to reset. It evaluates the one-bit word of
double-run entry types without inspecting each intervening run.

### Persistent rank at the critical mode length

An explicit [critical-length family](critical-mode-persistent-rank.md)
has rank three after every full run, at arbitrary register width. A three-bit
example retains rank four throughout arbitrarily many full runs.

### High-rank feedback fibres and critical block lengths

A high polar rank forces [feedback to factor through the upper image](high-rank-feedback-fibres.md).
This removes one queue bit and gives [polynomial trajectories for the identity quotient at every scale](identity-feedback-all-scales.md),
with no clock-rank assumption. [Lean](ClockFibreDecoration.lean) checks the two-order fibre argument.

The [critical alternating independent overwrite](critical-alternating-independent-overwrite.md)
is polynomial-time when the block length equals the shortened queue length.
At the original queue length the [alternating bound](exact-queue-length-four-state.md)
is \(\Delta_2^{\mathsf P}\), and the [bound with double runs](exact-queue-length-double-runs.md)
is \(\Delta_3^{\mathsf P}\). A [rank-four family](critical-rank-four-family.md)
transports four ordinals indefinitely in the unrestricted critical setting.

### Forced rank-two quadratic packets

[Ordered quadratic packet products](quadratic-forced-rank-two-products.md) are
computable in uniform polynomial time when each affine profile has at most
one realised quadratic alternative with rank above two. A full bin in a
gap between rank drops constrains the high-low clock coefficients via the
[kernel fibre criterion](QuadraticFibreKernel.lean).

[At the exact overwrite length](exact-queue-length-polynomial.md) the
complementary packet alternatives yield this property even with double runs,
improving the earlier oracle upper bounds to deterministic polynomial time.
[Lean](ComplementPacket.lean) checks the alternating finite packet lemma.
The [independent strict-alternation proof](independent-exact-polynomial.md)
also gives a canonical coefficient identity and a two-reset argument.

### Rank and channel limits for quadratic clocks

- [Bilinear clock folding](one-channel-affine-fold.md) partitions the parameter cube into affine cells with one quadratic test. The bound depends on the sum of initial ranks minus one per letter. A third-difference correlation calculation gives a width, profile and clock tradeoff. [Lean](RankStableFold.lean)
- [Carry-coded 3-colourability](quadratic-carry-scan-hardness.md) forces a cut at five states and rank four with one quadratic channel, or four states and rank three with two channels. Shared input-length graphs force the same answer and have total product rank two. The lower bound uses arbitrary label lookup. [Lean](OrderedCarryScanner.lean)
- [A hierarchy upper bound](quadratic-forced-rank-hierarchy.md) places fixed threshold \(r\) in the \((r-1)\)-st deterministic level of the polynomial hierarchy.
- [Rank retention](quadratic-carry-cuts.md) over unknown parameter blocks is NP-complete at rank three. The same scan with rank four gives another safe forced SAT construction via reflection. [Lean](CarryProbeRankFour.lean)
- [Medium overwrite](medium-overwrite-complement-obstruction.md) has joint-quadratic examples with both complementary ranks at least three, and examples with both ranks four. Increasing the packet size cannot extend the exact-length rank-two argument. [Lean](MediumOverwriteCounterexample.lean)

### Joint-quadratic small cores and rank hierarchies

- [Eight-state compiler](eight-state-joint-quadratic.md) evaluates all ordered joint-quadratic words on the full three-bit chain. A full unmarked bin fixes the quadratic clock's low slopes. [Lean table](OverwriteFourOrdinals.lean)
- [Canonical tail lift](canonical-core-tail-lifting.md) permits arbitrary triangular tails and reduces the full model to high-polar independent overwrite. [Exact affine transversal](CanonicalOverwriteAffineTransversal.lean)
- [Short and long runs](overwrite-double-shortened-length.md) are polynomial when the longest run fits the shortened register or a packet fits two raw queue lengths.
- [Sixteen-state packets](medium-sixteen-packets.md) leave a forced rank-three alternative in both intermediate clock scales. This covers all binary four-bit chains in \(\Delta_2^{\mathsf P}\). [Lean](MediumSixteenPackets.lean)
- [Residual clock masks](residual-clock-masks.md) give an independent eight-state solution and a general factorization for variable output masks. [Lean](ResidualClockMasks.lean)
- [One distinct unmarked map](quadratic-coincident-high-products.md) covers arbitrary scalar-clock products on three states. [Long motifs](parametric-long-motif-avoidance.md) give polynomial full-block parameter counting.
- [Quantified carry scans](quadratic-quantified-carry-cuts.md) force the answer for \(k\) alternating blocks at rank at most \(k+3\). [Lean](QuantifiedIntervalFlags.lean)

### Four-slot sign scale without an oracle

[At \(w=3,M=4\)](medium-four-slot-poly.md), every packet has rank at most three.
Either a sensitive profile pins the low quadratic on its affine fibre, or a finite
deterministic rule recovers subsequent colours on a mark-free bin.
This improves the four-slot case and the two-slot case with a supported weight-four bit to polynomial time.
[Finite replay](medium-four-slot-poly-replay.log)

### Sparse quadratic gaps and rank three

- [Sparse quadratic gaps](constant-profile-quadratic-bridges.md) give polynomial-time products for ordered letters of rank at most three under a constant-size affine profile and one quadratic bit. The runtime is quasipolynomial for logarithmic profiles. [Lean binary-prefix count](BinaryPrefixCover.lean)
- [Sixteen-state jointly quadratic trajectories](sixteen-state-joint-quadratic.md) are uniformly polynomial. The critical packet bound also gives a variable-width quasipolynomial compiler. [Critical packet proof](strict-critical-rank-three.md) · [Finite kernels](StrictCriticalPackets.lean)
- [Clipped motif avoidance](clipped-motif-eth-bound.md) and [rank-three tabular endpoints](rank-three-clipped-clock-eth.md) exclude \(N^{o(d)}\) time under ETH at logarithmic profile dimension \(d\). The endpoint reduction also forces a probe in every safe cut. [Replay](rank-three-clipped-clock-replay.log)

### Persistent rank four on thirty-two states

[Two complementary packets](width-thirty-two-rank-four.md) on the full five-bit
chain are both idempotent of rank four, with arbitrarily high quadratic clock
rank and arbitrarily long aligned packets. [Lean](WidthThirtyTwoRankFour.lean)

### Opposite low-rank alternatives and thirty-two states

- [Opposite low-rank alternative](opposite-low-rank-alternative.md) gives polynomial-time products at fixed affine-profile dimension when each alternative of rank at least four has an opposite alternative of rank at most two. A rank-three piece can certify a merge without a universal noncollision check.
- [Thirty-two jointly quadratic states](thirty-two-state-joint-quadratic.md) admit uniform evaluation with one NP oracle. The five-bit two-slot case is polynomial when the next sign bit has weight four or eight. [Central double bound](width-thirty-two-central-double.md) · [Higher phase change](separated-phase-double.md)
- [Low feedback terms and rare doubles](width32-rare-double-polar-compiler.md) give symbolic rank-three packet descriptions. [The periodic rank-four family](periodic-rank-four-double-compiler.md) is polynomial even with arbitrary quadratic rank and genuine doubles.
- [Fixed-profile rank hierarchy](fixed-profile-rank-hierarchy.md) saves an oracle level when every physical letter has bounded rank. [Symbolic bounded-polar products](symbolic-affine-clock-products.md) and [clipped local avoidance](fixed-profile-arbitrary-clipped-motifs.md) treat parameterized words on fixed intervals.

## Long strict plateaus and affine exceptions

- [Polynomial canonical-track compiler](canonical-tracks-with-mixed-slopes.md) allows arbitrary mixed rank when the pure quadratic in the offset of each strict plateau is nonzero. An event-free gap pins the quadratic clock on its even boundaries and makes the remaining affine-guard checks possible by elimination.
- [One affine exception per plateau](symbolic-plateau-carrier.md) gives the full raw table from a constant affine profile, one quadratic bit and one affine membership test. [Replay](symbolic-plateau-replay.log) · [Code](check-symbolic-plateau.py)
- [Few aligned exception intervals](width32-sparse-plateau-carrier.md) also gives polynomial endpoints with affine local feedback, arbitrarily large mixed rank and persistent ideal paths. The [affine-local persistent rank-four examples](affine-low-persistent-doubles.md) show that genuine doubles need not force rank three. [One exceptional plateau can restore every ordinary ordinal](isolated-carrier-identity.md). [Lean transition checks](CentralDoubleFacts.lean) · [Lean quadratic support](QuadraticFirstSupport.lean)
- [Affine-cell obstruction](affine-cell-carrier-obstruction.md) gives SAT-hard trajectories on three states. Even [one affine membership flag](affine-flag-three-colourability.md) suffices for hardness with one quadratic channel and rank-three letters on five states. [Shared forced cuts](shared-affine-flag-forced-cuts.md) encode any NP language with one safe six-state graph per input length.

- [Opposite-rank affine-flag hardness](opposite-rank-affine-flag-hardness.md) keeps one common three-point image for all unflagged letters, with realized rank four and rank two alternatives on the flag. The clock retains an NP-hard endpoint problem and admits a safe forced probe. [Lean cutoff inequality](ReversedFlagCutoff.lean) · [Lean table images](OppositeFlagScanner.lean)

- [Affine-local short carrier compiler](affine-local-short-carrier-compiler.md) gives deterministic polynomial evaluation for all taps at fixed trailing free dimension of the affine carrier, and for all but one tap choice at logarithmic trailing free dimension. It tolerates exponentially many flagged plateaus and arbitrary mixed rank. [Mandatory flip invariant](ordinary-to-ordinary-identity.md) · [Extremal-event lemma](robust-flag-extrema.md) · [Finite replay](mandatory-flip-replay.log)

## Polynomial trajectories on the full five-bit chain

- [Deterministic polynomial evaluation on all thirty-two jointly quadratic ordered states](thirty-two-state-polynomial.md) removes the NP oracle. The remaining affine-local clock is handled by [coarse units of arbitrary binary length](affine-local-coarse-compiler.md) and [symbolic rank-one certificates for short windows](short-coarse-rank-one.md). Long gaps pin the within-unit slopes from their ordinary even boundaries, including for the tap choice where a flagged excursion can restore the three ordinals. [Independent audit](coarse-unit-compiler-audit.md) · [Lean dense affine pinning](DenseAffinePinning.lean)

- [Six-bit corollary](sixty-four-state-polynomial.md). The full sixty-four-state jointly quadratic chain also admits deterministic polynomial trajectories. The additional five-slot independent-overwrite register uses exact doubled-run and rank-three packet regimes.

## The seven-bit frontier

- [Least sign weight eight](width128-strict-complementary.md) is polynomial for the 128- and 256-state canonical independent overwrite cores. The strict sixteen-slot pattern has rank at most four with the opposite-low property, checked over every scalar feedback word by a finite C++ replay.
- [Ideal paths can create physical events](width128-ghost-creation.md) in the remaining 128-state weight-four regime, even in a periodic word with no nonidentity virtual events. For a different clock where every boundary flips phase, [a bad guard can be erased](wrong-guard-restoration.md) by a single ideal carrier.

## Width-128 ideal retirement and endpoint synthesis

- [Polynomial trajectories with ordinal-preserving retirement](all-flip-affine-discrepancy.md) cover affine local discrepancy, including every-boundary flips, with arbitrary carrier rank and runs. The sufficient clock condition is decidable from neighboring plateaus.
- [Polynomial trajectories with nonaffine discrepancy and even flips](even-boundary-width128.md) use affine interval avoidance to handle created events without fixed raw-offset extrema. [Affine geometry](affine-interval-avoidance.md) · [Lean prefix test](AffineIntervalPrefix.lean)
- [NP-complete endpoint synthesis](physical-ghost-avoidance.md) uses a width-128 jointly quadratic physical clock. An affine choice of the binary cutoff and its high parameter realizes three-colourability via two surviving ordinals. [Lean transition tables](GhostReceiver.lean) · [Raw replay](physical-ghost-avoidance-replay.log)

## Polynomial trajectories through ten state bits

- [Strict-medium polynomial compiler](strict-medium-polynomial.md) handles every fixed \(w\) with \(M<w-1<2M\), for arbitrary higher sign bits and feedback ranks. Ordinary even boundaries pin the quadratic clock inside a long identity gap. The [independent audit](strict-medium-independent-audit.md) treats short and clipped plateaus and the exact-length edge case.
- [Adjacent carrier gaps](pinned-adjacent-carriers.md) reduce positive tags to [two-order affine decision-list avoidance](affine-decision-list-avoidance.md) with affine-valued numerical bounds. All-false events are handled by fixed extremal witnesses. [Lean forced-bit test](FirstOneWithForcedBits.lean) · [Finite replay](two-order-replay.log)
- [Full ten-bit consequence](ten-state-bits-polynomial.md) gives polynomial evaluation on up to 1024 ordered states. The scale split combines the strict-medium compiler, exact-length and long-run bounds, and the finite complementary check.
- [Local-channel lower bound](one-bit-local-channel-barrier.md) shows that one common Boolean bit and one varying affine bit per target still require at least \(m-1\) common affine readouts to decode \(m\) independent OR targets. The bound is sharp.

## Polynomial evaluation at every fixed state width

- [Strict two-run rank theorem](strict-long-medium-opposite-low.md) closes \(w<M<2w\). The first run has four routes up to the first opposite-sign letter. Rank four forces two feedback tests whose complementary values eliminate two routes. [Exact examples](long-medium-replay.log)
- [Fixed-width theorem](fixed-width-quadratic-trajectories.md) exhausts all sign scales and gives a polynomial evaluator for every fixed raw state bit count. It gives polynomial canonical suffix-safe cuts and a barrier to hardness via this uniform fixed-width model.
- [Lean two-order compatibility and avoidance](TwoOrderLeading.lean) checks which leading coordinate in the second order is possible after a leading coordinate in the first order has been specified. [Axiom audit](two-order-leading-audit.log)

## Quasipolynomial evaluation at variable state width

- [Uniform theorem](fixed-width-quadratic-trajectories.md) runs in \(2^{O((\log N)^3)}\) time with the decoder, raw width and binary interval supplied. It constructs the canonical cut when the terminal predicate is polynomial-time.
- [Strict-medium effective carrier](strict-medium-variable-width.md) includes the residue-match slope condition in the carrier. A positive macro anchor restricts that slope to at most 32 values. The long-gap search intersects only a constant number of branch sets, even though the full alphabet has polynomially many labels.
- [Checked 2,048-state examples](LongMediumExamples.lean) give complementary ranks \(4,2\) and \(3,3\), with the rank-three maps both fixing their images. [Axiom audit](long-medium-lean-audit.log)

## Recognizing the order promise

- [Order recognition](ordered-decoder-recognition.md) is polynomial for joint quadratic decoders at variable width and coNP-complete for joint cubic decoders. Cubic hardness holds for letters reading one state bit with at most two outputs.

## Sharp width threshold for the tabular quadratic clock

- [Three states](three-state-log-profile-polynomial.md) admit exact binary-interval evaluation in \(2^{O(d)}N^{O(1)}\) time. Unary event avoidance in a clipped interval only requires affine-fibre interpolation. The result also applies to wider maps with a unary three-ordinal decoder. [Lean image transport](OrderedThreeState.lean)
- [Four states](width-four-eth.md) exclude \(N^{o(d)}\) time at \(d=\Theta(\log N)\) under ETH, even for five fixed ordered idempotents of rank at most three. The terminal suffix monitor also yields a forced readout in a safe graph. [Replay](selector-width-four-replay.log)
- [One shared graph on five states](shared-five-state-clipped-probes.md) packs the queries for all inputs of a fixed verifier. Its size is \(2^{O(\sqrt m)}\) times a polynomial, where \(m\) is the verifier clause count. [Lean routing](PackedQueryRouter.lean)

## Uniform polynomial evaluation in two physical packet ranges

- [Critical doubled scale](critical-supported-double-uniform.md) is polynomial at variable width for \(M=w-1\) with weight \(2M\) supported. Every rank-three packet either fixes the fine residue coefficients or imposes one scalar feedback equation. An event-free reference bin therefore yields exact reconstruction or a constant-profile bridge search.
- [Fractional long-medium margin](long-medium-fractional-margin-uniform.md) gives uniform polynomial time for \(w<M<2w\) with \(M-w\ge\epsilon M\) for fixed \(\epsilon>0\). This preserves the full opposite-low rank promise while reducing the profile dimension in symbolic gaps.
- [Lean sharp examples](CriticalDoubleColourExamples.lean) check both complementary images of rank three at the doubled scale and the counterexample to requiring the early survivor's head unconditionally.

## Uniform polynomial evaluation at the full critical scale

- [Strict critical compiler](strict-critical-polynomial.md) closes \(M=w-1\) when the sign omits weight \(2M\), with arbitrary higher sign weights. A product on three roles, allowing aliases, reduces nonidentity to an interior vulnerability or one explicit physical seam. The seam fixes the initial residue slopes throughout a long identity span. [Normalized transport](uniform-transport-vulnerability.md) · [Empty-carrier specialization](empty-transport-carrier.md)
- [Anchored avoidance](anchored-full-cube.md) treats a quadratic event on a common affine carrier with one optional row per carry. High-only clipping permits a bounded-rank high anchor even when the low carrier rank is large.
- [Lean product criterion](OrderedThreeState.lean) proves that an ordered three-state product can be identity only when all its factors are identity. The [narrow long-medium representation](delta-one-strict-route-alphabet.md) derives a common carrier matrix for \(w=M-1\) on singleton runs.

## Guarded polynomial paired-plateau evaluation

- [Guarded opposite-low products](guarded-opposite-low.md) give full-block symbolic merger and transport at logarithmic profile dimension when ranks above two require an affine small-profile carrier or one prescribed quadratic sample.
- [Uniform strict medium](strict-medium-uniform-paired-guard.md) handles \(M<w-1<2M\) for all deficits when weight \(2M\) is absent. [Supported weight \(2M\)](strict-medium-second-weight.md) is polynomial at fixed fractional deficit. [Bounded next phase and the exact raw boundary](supported-double-bounded-next-uniform.md) give polynomial endpoints for all deficits at bounded next scale and all scales at \(w=2M\).
- [Small-deficit obstruction](small-deficit-guard-obstruction.md) gives complementary rank three for every fine profile in a family of individual \(4M\)-packets. The useful guard comes from a longer physical word. [Replay](ambiguity-replay.log)
- [Narrow long-medium progress](control-one-strict-singletons.md) gives polynomial strict-singleton evaluation for \(w=M-1\) and control tap one. A [separate real-double guard](real-double-guard.md) bounds the fine slopes to two values in a rank-three true double.

## A narrow physical polynomial case and exact-rank tabular hardness

- [Unit control tap with real doubles](control-one-real-doubles.md) closes the narrow long-medium range w=M−1 at control tap one for arbitrary later sign weights. Rank-three doubles pin fine coefficients, and the surviving singleton interiors bound coarse coefficients by an exact prohibition of adjacent zeros.
- [Exact-rank-three lower bound](width-four-eth.md#every-letter-can-have-rank-exactly-three) uses a least significant phase bit to factor the reset and latch into rank-three idempotents while preserving the full scan and forced probe. [Lean factorizations](RankThreeClockFactors.lean)

## Uniform evaluation just below the raw sign scale

- [Both control taps at \(w=M-1\)](strict-delta-one-polynomial.md) give uniform polynomial evaluation for arbitrary later sign weights. In the zero-control case rank preservation forces a two-run head comparison. The resulting mark-free scalar pin combines with the real-double guard and the exact three-image macro search. [Raw guard replay](check-delta-one-guards.py)
- [Persistent rank three with unconstrained fine slopes](near-exact-rank-three-persistence.md) shows why the pin uses rank-sensitive adjacent modes. It also gives an explicit failure of closure of joint degree two under translating the physical clock by a half-run.

## Uniform polynomial trajectories for the full joint-quadratic decoder

- [Uniform polynomial theorem](fixed-width-quadratic-trajectories.md) evaluates a supplied binary interval on the numerical chain with variable state width, when all output coordinates have joint degree at most two and all letters are ordered.
- [Long-medium singleton modes](strict-long-medium-all-margins-uniform.md) give exact symbolic merge and transport for aligned and half-offset runs. Their mode recurrence fixes the scalar on an identity span and restricts the possible coarse slopes. [Independent recurrence replay](rescue-replay.log)
- [Full affine sign](affine-sign-lift.md) incorporates [real-double guards](real-double-finite-slopes.md) to close the entire long-medium range. [Remote supported doubles](remote-supported-double-assembly.md) use the shifted solver to close the final strict-medium range with a supported doubled sign bit.
- The same uniform bound evaluates the canonical suffix-safe cut for polynomial-time terminal predicates. The earlier tabular width-four lower bound concerns explicit affine-profile lookup tables, which are more expressive than joint-quadratic output coordinates.

## Cubic physical clocks and read-once cut lower bounds

- [Four-state cubic clocks](cubic-four-state-polynomial.md) admit uniform polynomial exact endpoint evaluation on binary intervals. The four-point truth table reduces rank-three transport to one quadratic scalar and a constant number of affine readouts. The [eight-state construction](cubic-ordered-sat.md) gives the next binary-width case, where endpoint evaluation and forced probes are NP-hard. [Lean truth table](CubicFourStateTables.lean) · [Audit](cubic-four-state-tables-audit.log)
- [Pure cubic clock hardness](pure-cubic-clock-sat.md) keeps every upper output jointly quadratic at 128 states. Adding cubic clock monomials to the single state-independent least significant output gives NP-hard forced probes and a lexicographic endpoint family complete for \(\Delta_2^{\mathsf P}\). Order recognition stays polynomial for the pure-clock cubic promise. [Lean packet and scan proofs](PureCubicPacket.lean) · [Audit](pure-cubic-packet-audit.log)
- [Expander cuts](expander-shift-cut-read-once.md) force exponential size for adaptive read-once evaluation with constant advantage on uniform probes. One construction uses saturated unit shifts. A second uses four states, one start, one forbidden state and a linear-size indexed OBDD. Both admit polynomial read-eight cuts. The same lower bound holds for one flag in a sparse pinned covering list with a total selector. [Lean shift forcing](OrderedParityForcedCount.lean) · [Lean four-state forcing](OrderedSingleStartScan.lean) · [Audit](ordered-expander-cut-audit.log)

## Rank collapse for arbitrary appends and the shared cubic construction

- [Two-queue-length image bound](complete-overwrite-rank-bound.md) proves that independent overwrite has rank at most five after \(2n\) shortened steps, with arbitrary signs and append functions. Five images persist in an explicit alternating example. This rules out a faithful embedding of six representatives over arbitrarily long words in this model. [Lean long run and final injection](OverwriteImageBound.lean) · [Audit](overwrite-image-bound-audit.log)
- [One unrestricted lowest output](one-arbitrary-low-coordinate.md) confines the full-width endpoint problem to \(\mathsf{FP}^{\Sigma_7^{\mathsf P}}\) when the higher outputs are jointly quadratic. A fresh or fibre-constant lowest output lowers the bound to \(\mathsf{FP}^{\Sigma_4^{\mathsf P}}\). At eight states and bounded fresh clock degree at least three, the top-bit endpoint problem is \(\Delta_2^{\mathsf P}\)-complete. [Lean ordered tail monitor](OrderedTailMonitor.lean)
- [Pure cubic clock at eight states](pure-cubic-eight.md) gives NP-hard exact endpoints, full-product rank-one tests, and a fixed forced probe with one start and top taboo. All cubic terms are in the fresh lowest coordinate. [Lean](PureCubicEight.lean) · [Audit](pure-cubic-eight-audit.log)
- [Shared sixteen-state cubic graph](shared-cubic-sixteen.md) gives one graph per length for every NP language, retaining full product rank two and the input as a literal clock field. General uniform cut synthesis in this class is equivalent to \(\mathsf P=\mathsf{NP}\), while the nonuniform polynomial-size cut bound is equivalent to \(\mathsf{NP}\subseteq\mathsf{P/poly}\). [Lean](SharedCubicSixteen.lean) · [Audit](shared-cubic-sixteen-audit.log)
- [Syntactic read-k cuts](expander-cut-read-k.md) extend the expander separation to adaptive rereads, with a growing read limit at polynomial description size. The lower bound transfers to a literal projection of the sixteen-state cubic cut and to one membership flag of a sparse pinned covering list. [Lean support coloring](ReadKSupportColoring.lean) · [Audit](read-k-support-coloring-audit.log)

## One comparison with fixed shift wires and mixed cubic clocks

- [Minimum-width threshold-shift compiler](threshold-one-copy.md) implements each ordered map on \(d+1\) states with \(d\) physical bits and exactly \(2d^2\) letters. The \(d\)-step rank bound is sharp and makes the register width optimal. The compiler preserves forced probes, including PSPACE-complete shared probes with constant-depth polynomial-size clock circuits. The fixed-deficit hierarchy and the advised cut bound follow from rank-indexed blocks. [Lean](ThresholdLabelCopy.lean) · [Audit](threshold-label-copy-audit.log)
- [Two-copy threshold-shift compiler](arbitrary-high-threshold-shifts.md) reduces the block length to linear using a longer register. At horizon \(n\le d\) the exact maximum rank is \(2^{d-n}+n\); at longer horizons it is \(d+1\). On these fixed shift wires, a joint cubic degree bound makes the endpoint and canonical cut polynomial-time computable. [Lean](ThresholdShiftCompiler.lean) · [Audit](threshold-shift-compiler-audit.log)
- [Mixed cubic second level](cubic-second-level.md) forces a \(\Sigma_2^{\mathsf P}\)-hard probe at joint degree three with sixteen states, one start and a top-only taboo. The same nested scan has a \(\Delta_3^{\mathsf P}\)-complete lexicographic endpoint family. [Lean](CubicSecondLevel.lean) · [Audit](cubic-second-level-audit.log)
- [Fixed state-quadratic part](fixed-state-quadratic-clock-ph.md) gives \(\mathsf{FP}^{\Sigma_9^{\mathsf P}}\) evaluation when the clock coefficients of the linear state terms have bounded degree and pure clock offsets are arbitrary circuits. The mixed cubic construction changes the state-quadratic part with the clock. [Lean ordered insertion](BoundedClockInsertion.lean) · [Audit](bounded-clock-insertion-audit.log)

## PSPACE-complete forced probes at joint degree six

[Joint degree-six compiler](joint-degree-six-pspace.md) replaces the previous degree-eleven cut and degree-fourteen full-rank bounds with degree six for both. It retains a polynomial physical width and the original clock bits as a literal probe subfield. Two ordered pads cancel the highest coefficient of the periodic arithmetic selector. Reusing the unchanged arithmetic mode in the prefix retracts the full chain to the logical codes within the same degree. Shared PSPACE-complete probes persist at exact full product rank one. [Lean pad identities](DegreeSixArithmeticPads.lean) · [Lean retraction](OrderedRankRetraction.lean) · [Pad audit](degree-six-arithmetic-pads-audit.log) · [Retraction audit](ordered-rank-retraction-audit.log) · [Finite assembly replay](degree-six-assembly-replay.log)

## Joint degree five with exact full product rank

- [Cross-mode cancellation](joint-degree-five-pspace.md) gives a joint degree-five compiler at polynomial physical width. The validation and arithmetic modes share the highest homogeneous part. A compensating swap of two slots lets an aligned prefix retract the full chain at the same degree. Shared PSPACE-complete forced probes persist at exact rank one. [Lean exact prefix image](FilledOrderedRankRetraction.lean) · [Audit](filled-ordered-rank-retraction-audit.log) · [Assembly replay](degree-five-assembly-replay.log)
- [Retraction in the validation loop](degree-five-inline-retraction.md) uses a quadratic high-prefix shift in both normalization slots. The high prefix vanishes in at most two challenges and the leading compiled identity letter fixes exactly the required image. [Lean order and high shift](ValidationPrefixClip.lean) · [Audit](validation-prefix-clip-audit.log)
- [Arithmetic during both modes](joint-degree-five-run-through.md) gives an independent degree-five PSPACE compiler preserving trajectories and both forcing witnesses, with validation disabling arithmetic changes by its entering scratch. [Lean](DegreeFiveRunThrough.lean) · [Audit](degree-five-run-through-audit.log) · [Replay](degree-five-run-through-replay.log)
- [Streamed cubic comparison](streamed-cubic-comparison.md) gives globally ordered cubic forward and inverse templates and an exact adjacent move. A state-independent raw clock of bounded degree and polynomial stack height cannot load arbitrary target strings by canceling pushes and pops at a fixed address. Aligned block replay gives polynomial time from an empty stack. [Lean comparison](StreamedCubicComparison.lean) · [Lean replay](AlignedStackReplay.lean)

## Arithmetic of degree four and low-degree stack schedules

- [Quartic upward arithmetic](quartic-upward-arithmetic.md) implements the conditional binary increment on a polynomial-width register with two affine phase controls. An ordered half-clamp lets the logical factorization use upward moves alone. This isolates the remaining degree-four requirement in validation and scratch initialization.
- [Stack replay with arbitrary initial contents](streamed-cubic-comparison.md#starting-with-a-nonempty-stack) gives a deterministic quasipolynomial algorithm at polynomial height and fixed degree by testing low-weight points of each block-index subcube. At a fixed target address, the joint-degree-\(D\) bound on the logarithm of the number of possible stack outputs improves to \(O_D((1+\log(H+1))^{D-1})\).

## PSPACE-complete forced probes at joint degree four

- [Quartic PSPACE compiler](joint-degree-four-pspace.md) uses work value \(tM+i\) for old state \(i\) at layer \(t\). All moves are upward and preserve both witnesses forcing the probe. One shared graph per input length still suffices. The physical state address is polynomial, while the physical chain can have exponential width. [Lean offset factorization](UpwardOffsetFactorization.lean) · [Audit](upward-offset-factorization-audit.log)
- [Guarded upward packet](quartic-guarded-up.md) checks a gate trace, executes the matching move and restores its guard at degree four. The highest-degree low terms share affine phase selectors. [Lean](QuarticGuardedUp.lean) · [Audit](quartic-guarded-up-audit.log) · [Replay](quartic-guarded-up-replay.log)
- [Prepared quartic arithmetic](quartic-prepared-arithmetic.md) embeds carry preparation and the dummy direction in the four-stage word. [Lean](QuarticPreparedArithmetic.lean) · [Audit](quartic-prepared-arithmetic-audit.log)
- [Quadratic challenge barrier](quadratic-trace-challenge-barrier.md) bounds the probabilistic degree of pointwise quadratic trace verifiers by the number of fresh outputs. A [temporal Gray verifier](quartic-gray-trace-validation.md) can instead check NAE clauses at degree four, with exact rank one or two. [Lean coefficient extraction](QuadraticTraceChallenges.lean) · [Lean monitor](QuarticGrayTraceValidation.lean)
- [Direct guard capacity](quartic-direct-guard.md) bounds the number of surviving low flags over a common coarse fibre. Two disjoint cubic terms obstruct a direct latch with a quadratic work shift, including challenge-dependent off-code extensions. [Lean](DirectGuardCapacity.lean) · [Audit](direct-guard-capacity-audit.log)

## Quartic synchronization and width constraints

- [Exact full product rank one](quartic-rank-one-prefix.md) adds one clock bit with affine-compatible changes to the left shift. After \(4p+2\) transitions every physical start agrees, while the shared forced probes and endpoint evaluation remain PSPACE-complete. A second initialization preserves arbitrary rank on the entire initial numerical interval. [Lean](QuarticRankOnePrefix.lean) · [Audit](quartic-rank-one-prefix-audit.log) · [Replay](quartic-rank-one-prefix-replay.log)
- [Saturated shift rigidity](shift-slot-rigidity.md) classifies ordered replacements with one fixed state derivative. In the four-slot scheduler a change in just the left-shift slot can exchange the saturation polarity. [Lean](ShiftSlotRigidity.lean) · [Audit](shift-slot-rigidity-audit.log)
- [Quartic phase rigidity and half-clamp](quartic-half-clamp-obstruction.md) gives a synchronized guarded switch and pins the two affine phase controls when the existing quadratic shift and cubic flag signatures are fixed. [Lean](QuarticPhaseRigidity.lean) · [Audit](quartic-phase-rigidity-audit.log)

## Computing full product rank at joint degree four

- [Rank one versus two](quartic-rank-threshold.md) is PSPACE-complete for an explicitly given joint-degree-four decoder and a binary horizon. An affine lane transfer sends the initialized upper track to an invariant strip. The lower track joins it precisely when the simulated threshold answer is positive. The physical width can be exponential. [Lean](QuarticRankThreshold.lean) · [Audit](quartic-rank-threshold-audit.log) · [Replay](quartic-rank-threshold-replay.log)
- [Exact rank counting](quartic-rank-counting.md) uses invariant parameter prefixes to represent the number of satisfying assignments to any polynomial-space predicate, plus the known baseline. [Lean rank sum](LaneRankSum.lean) · [Audit](lane-rank-sum-audit.log)
- [Comparator phase obstruction](comparator-phase-obstruction.md) proves that programming two independent target reads with the existing forward and backward letters requires degree five. [Lean](ComparatorPhaseObstruction.lean) · [Audit](comparator-phase-obstruction-audit.log)
- [Synchronized tail promotion](synchronized-tail-promotion.md) rules out placing one further tail bit at the alignment plane by a matched pair of ordered quadratic copy and carry replacements. [Lean](SynchronizedTailPromotion.lean) · [Audit](synchronized-tail-promotion-audit.log) · [Replay](synchronized-tail-promotion-replay.log)
- [Program prefix doubling](program-saturation-obstruction.md) also obstructs target-dependent comparison programs. Any ordered upper-half extension of the doubling prefix leaves too few output values for a changing highest-work cubic coefficient. [Lean](ProgramSaturationObstruction.lean) · [Audit](program-saturation-obstruction-audit.log)

## Quartic compilation with polynomial width and exact full rank

- [Rotated ordered compiler](quartic-polynomial-width.md) changes the macro boundary to the expanded work register. The positive and reflected pads decode the same physical work value, so one degree-four decoder supports guarded upward and downward moves. This gives PSPACE-complete forced probes at polynomial physical width. [Lean](QuarticRotatedCompiler.lean) · [Audit](quartic-rotated-compiler-audit.log) · [Replay](quartic-rotated-compiler-replay.log)
- [Exact full image](quartic-full-image.md) treats the sole overflow code in the full raw chain and absorbs it in the reflected initial factor. The width sharpens to \(O(m^3)\), and exact rank is preserved. This gives PSPACE-completeness for rank one versus two and for shared forced probes even under full-chain rank one, at polynomial width. [Lean](QuarticFullImage.lean) · [Audit](quartic-full-image-audit.log) · [Replay](quartic-full-image-replay.log)
- [Sparse program comparator](sparse-program-comparator.md) realizes ordered forward and backward comparison from a target-dependent program register at degree four. Its active quarter doubles and its upper program fibers have size two. [Lean](SparseProgramComparator.lean) · [Audit](sparse-program-comparator-audit.log)
- [Maximal nonidentity rank](maximal-ordered-rank.md) gives deterministic polynomial endpoint and canonical-cut evaluation at rank at least \(15N/16\) in degree four. It also characterizes compatibility of consecutive extremal letters and bounds invariant-lane padding for the earlier rank-test decoder. [Compatibility Lean](MaximalRankCompatibility.lean) · [Padding Lean](SpectatorRankObstruction.lean)

## Cubic rank tests, transport obstructions and bounded-fibre evaluation

- [Cubic rank tests](cubic-second-rank.md) duplicate each candidate to normalize every raw start. Rank one versus two is \(\Sigma_2^{\mathsf P}\)-hard on sixteen states. Invariant prefixes give an exact witness-counting formula and a \(\Sigma_3^{\mathsf P}\)-complete threshold problem in the verifier-indexed family with exponential physical width. [Lean](CubicSecondRank.lean) · [Audit](cubic-second-rank-audit.log)
- [Top latch obstruction](cubic-latch-capacity.md) shows that an extra clock sector cannot promote the sixteen-state decoder's answer to a new persistent highest bit. An AND or OR on the top pair would merge three consecutive blocks and force incompatible parities in the next row. [Lean](CubicLatchCapacity.lean) · [Audit](cubic-latch-capacity-audit.log)
- [Carry scheduling obstruction](cubic-carry-schedule-obstruction.md) excludes every raw-clock scheduling of the upper rows of the saturated left shift, right shift and carry cell used by the quartic packet. The XOR of their three addresses forces a quadratic signature that is incompatible with numerical order. [Lean](CubicCarryScheduleObstruction.lean) · [Audit](cubic-carry-schedule-obstruction-audit.log)
- [Transport rigidity](cubic-transport-rigidity.md) gives further obstructions to matching the quadratic signatures across slots or fusing the forward and backward transport pairs. [Lean](CubicTransportRigidity.lean) · [Audit](cubic-transport-rigidity-audit.log) · [Replay](cubic-transport-rigidity-replay.log)
- [Bounded-fibre cubic evaluation](bounded-fibre-triangular-cubic.md) gives polynomial-time exact endpoints and canonical-cut labels for triangular letters with at most two inputs per fibre, even at exponential physical width and after arbitrary rank loss. For explicit cubic rows the promise is polynomial-time checkable. The three-point extension gives a fixed-level upper bound under triangularity of the closed upper prefix. [Lean](CubicFibreModes.lean) · [Audit](cubic-fibre-modes-audit.log)

## Dense cubic counting, general bounded fibres and elimination of the rank clock

- [Dense cubic increment](cubic-live-transport.md) uses a state sentinel to select the first carry step. The ordinary sweep restores the sentinel, giving a full \(2p\)-slot binary packet with quadratic work letters and one affine phase bit. [Lean](CubicLiveTransport.lean) · [Audit](cubic-live-transport-audit.log)
- [Scalar counting](cubic-scalar-count.md) applies the packet to a delayed fresh scratch bit. Two copies per clock colour give an exact count and yield \(\#\mathsf P\)-hard endpoints and a \(\mathsf{PP}\)-hard point-bit query at joint degree three and exponential physical width. A complementary pass gives an exact maximum among the included midpoint probes in every safe cut. [Lean](CubicScalarCount.lean) · [Finite replay](cubic-scalar-count-replay.log)
- [Removing the rank clock](maximal-rank-clock-elimination.md) reduces testing the maximal nonidentity rank to one last letter. The same local pair laws yield exact suffix evaluation in time polynomial per bad pair, without an extremal product-rank promise. [Lean](ExtremalRankTerminal.lean) · [Audit](extremal-rank-terminal-audit.log)
- [Bounded block triangularity](bounded-fibre-block-triangular.md) gives uniform fixed-level polynomial-hierarchy evaluation for bounded-degree, bounded-fibre words with bounded closed blocks. A squared-deviation potential eliminates the intermediate dyadic-fibre promise. [Lean](PrefixFibrePotential.lean) · [Audit](prefix-fibre-potential-audit.log)
- [Rectangular fibre bands](rectangular-fibre-bands.md) remove the closed-block requirement from the structural result. All but a bounded number of rows form signed shift bands, and at degree three a long band can shift left by at most one position. [Lean](RectangularPairGap.lean) · [Audit](rectangular-pair-gap-audit.log)
- [Four-fibre SAT probe](cubic-four-fibre-forced-sat.md) forces the SAT answer in every coherent cut of a safe eight-state cubic word with no fibre larger than four. The same construction distinguishes full ranks one and two. [Lean](CubicFourFibrePackets.lean) · [Audit](cubic-four-fibre-packets-audit.log)
- [Four-status quantifier stack](cubic-four-status-stack.md) rules out a particular four-slot nested quantifier interface for arbitrary physical width. The width localization is analytic. The finite check uses native LRAT execution in Lean and has a separate SMT replay. [Certificate](QuantifierStackCertificate.lean) · [Audit](quantifier-stack-certificate-audit.log)

## Validity latches, full-order scratch histories and fixed counting probes

- [Stateful cubic latch](cubic-stateful-latch.md) preserves the work index while AND-ing validity bits. The same packet has execute and reset modes on its unchanged compact code. One clipped validator block and two final packets give a full binary schedule for a single candidate. [Lean](CubicStatefulLatch.lean) · [Audit](cubic-stateful-latch-audit.log)
- [Cubic work comparison history](cubic-clock-history.md) retains a complete clock-dependent linear work comparison across the carry sweep using logarithmically many scratch rails. Its sample ends in a lower rail. The affine companion bound rules out restoring a discarded parity bit in the upper word under the original two-phase interface. [Lean](CubicClockHistory.lean) · [Audit](cubic-clock-history-audit.log)
- [Exact scratch read limits](cubic-guard-obstruction.md) classify the scalar work directions that can be read at the final right slot. An append reading a lower scratch bit via a nonlinear ordered test cannot preserve the right letter's two leading work rows. [Lean](CubicGuardReads.lean) · [Audit](cubic-guard-reads-audit.log)
- [Fixed counting probes](cubic-count-forced-probes.md) force one point label in every coherent cut. Threshold uses a succinct initial interval and is \(\mathsf{PP}\)-hard. Exact equality uses one start and a unique allowed terminal state. [Lean](CountForcedProbe.lean) · [Audit](count-forced-probe-audit.log) · [Replay](count-forced-probe-replay.log)
- [Saturating count prefix](saturating-count-prefix.md) reaches a fixed probe from a singleton start precisely above threshold. A direct reset with affine upper rows is unavailable on the original full clock face. [Lean](SaturatingCountPrefix.lean) · [Audit](saturating-count-prefix-audit.log)

## Dense addressed moves and boundaries of cubic scheduling

- [Cubic target-specific move](cubic-feed-history.md) turns the work comparison into padding bits read by the next carry. It realizes an arbitrary controlled upward adjacent move on a polynomial-width canonical embedding. The one-way family has a deterministic polynomial evaluator. [Lean](CubicFeedHistory.lean) · [Audit](cubic-feed-history-audit.log) · [Replay](cubic-feed-history-replay.log)
- [Borrow companion](cubic-borrow-companion.md) shares the positive packet's quadratic signature and implements a decrement into the adjacent compact band. Iterating the signed packet requires a compatible band transfer.
- [Affine-mode latch evaluation](affine-latch-boundary.md) evaluates the full delayed scalar latch in polynomial time at polynomial width. A fixed cubic mode on four address bits suffices for NP-complete advance detection in the compact recurrence. [Lean](AffineLatchBoundary.lean) · [Audit](affine-latch-boundary-audit.log)
- [Repeated compact cycles](cubic-compact-cycles.md) give a dense eight-packet clock for two arbitrary quadratic conditions. In the literal additive-feed affine-mode family, three independent conditions already defeat every shared full-cube schedule. [Lean](CubicCompactCycles.lean) · [Audit](cubic-compact-cycles-audit.log) · [Replay](cubic-compact-cycles-replay.log)
- [Dynamic interval rank](dynamic-cubic-rank.md) encodes a third-level existential test as existence of a rank-two block on sixteen states, and a fourth-level oracle computation in the last retaining address. Its query chooses an interval product. [Lean](DynamicCubicRank.lean) · [Audit](dynamic-cubic-rank-audit.log)
- [Extremal influence](max-lookahead-capacity.md) identifies the affine support of a maximum-lookahead derivative and the odd prefix fibres that exclude separated own-state monomials. The [quadratic fold bound](cubic-fold-capacity.md) limits where exact raw binary folds can be selected on one jointly cubic clock cube. [Influence Lean](MaxLookaheadCapacity.lean) · [Fold Lean](CubicFoldCapacity.lean)

- [Signed arithmetic at joint degree three](dense-cubic-bidirectional-arithmetic.md) implements alternating additions and subtractions on a common logical work range using padded compact codes. Its delayed cubic guard can include a fixed linear work tap. The [signed evaluator](signed-cubic-clock-evaluation.md) is polynomial for clock-only guards and uses NP queries for a single fixed threshold. [Lean](CubicBandBridge.lean) · [Audit](cubic-band-bridge-audit.log)
- [Pending-band alias obstruction](cubic-pending-alias-stack.md) excludes a three-high-status single-square flush even with only one retained scratch bit. The high outputs alone admit an explicit four-letter countermodel. [Lean kernel certificate](AliasStackKernelCertificate.lean) · [Audit](alias-stack-kernel-audit.log)

## Joint cubic compilation at polynomial physical width

- [Polynomial-width cubic compiler](cubic-polynomial-width-compiler.md) compiles arbitrary succinct ordered words with fixed checkpoint encodings. It gives PSPACE-complete forced labels on safe words with a polynomial number of physical states. [Lean trace invariant](CubicGuardedTrace.lean) · [Audit](cubic-guarded-trace-audit.log) · [Raw flag schedule replay](cubic-flag-schedule-replay.log)
- [Signed test pads](cubic-target-signed.md) implement full address equality or multiple quadratic guard tests without increasing the joint degree. A failed pad test clears the carry before the work digits. [Lean](CubicTargetSigned.lean) · [Replay](cubic-target-signed-replay.log)
- [Affine addressed gates with a fixed tap](dense-cubic-seam-moves.md) use two short runs in a periodic work pattern. Falling edges implement both conjugating translations in dense cubic time. [Lean](CubicSeamMoves.lean)
- [First selection on thirty-two states](cubic-first-selection.md) retains both committed labels while scanning universal predicates. The exact-rank-two endpoint problem in the explicit verifier family is complete for the third deterministic level of the polynomial hierarchy. [Lean](CubicFirstSelection.lean)

## Full-chain cubic rank and odd-field evaluation

- [Cubic full-rank threshold](cubic-rank-one-or-two.md) gives exact rank one or two on the entire polynomial-width physical chain, with every clock address ordered. It also gives full-rank-two safe forced probes and a rank-counting extension. [Lean arithmetic](CubicRawRankThreshold.lean) · [Replay](cubic-rank-one-or-two-replay.log)
- [Live reset](cubic-live-reset.md) synchronizes all raw starts to a valid simulated trajectory and gives safe forced probes at exact rank one. [Lean](CubicLiveReset.lean) · [Replay](cubic-live-reset-replay.log)
- [Finite-horizon terminal interpolation](cubic-terminal-rank.md) uses the absorbing negative underflow orbit to obtain a second rank reduction. The interpolation is ordered at legal addresses, and an explicit decreasing pair shows why it cannot simply replace the all-clock construction. [Lean](CubicTerminalRank.lean)
- [Odd-characteristic quadratic trajectories](ordered-odd-field-quadratic.md) give a polynomial-time ordered endpoint and cut evaluator at arbitrary binary width. [Lean field and order lemmas](OrderedOddQuadratic.lean)
- [Odd prime polynomial products](odd-prime-ordered-word-products.md) evaluate cubic products at polynomial physical width even without order, using bounded affine observations from the literature and a constructive clock compression. The [quadratic ternary specialization](order-free-ternary-quadratic-products.md) uses at most eight observations per output.

## Quartic compilation over the ternary field

- [Joint quartic compiler](ternary-quartic-polynomial-width.md) gives PSPACE-complete endpoints and safe forced labels at polynomial physical width, and a modular-circuit lower bound with the same modulus as the decoder. [Lean](TernaryQuarticPacket.lean)
- [Exact full rank](ternary-quartic-rank.md) uses the complete clock cube. The upper preset absorbs the accepting work orbit, giving rank one on acceptance and two on rejection. [Lean](FThreeQuarticRank.lean)
- [Sixteen-state SAT probe](ternary-quartic-forced-sat.md) uses two identical scans and an ordered bridge. The same word forces the SAT bit in every cut and has exact rank one or two. [Lean](TernaryQuarticForcedSat.lean)
- [Eight-state lexicographic readout](ternary-quartic-lex.md) gives a complete endpoint problem for the second deterministic level of the polynomial hierarchy. The [four-state one-colour case](ternary-single-colour-width-four.md) has a polynomial product algorithm. [Lean](TernaryQuarticLex.lean)
- [Order recognition](order-recognition-degree-frontier.md) is polynomial at joint degree two and coNP-complete at three over fixed finite fields with binary clocks. [Lean](CubicOrderRecognition.lean)

## Mixed moduli and growing physical width

- [Mixed-modulus cut lower bounds](mixed-modulus-cut-lower.md) cover conjunctions of CRT-product tests and bounded terms over different prime characteristics. A fixed constant-width rank-one family contains all the required inner-product probes. [Lean cover and obstruction](MixedModulusCutCover.lean)
- [Depth-two cut lower bounds](depth-two-mixed-modulus-cuts.md) use the same type of probes with a linear verifier. The bound is exponential in the number of pins and nearly exponential in the indexed description length.
- [Source-class bounds](acc-cut-source-frontier.md) identify the exact nonuniform question at constant and polynomial physical width. They also give fixed-exponent and logspace-uniform consequences and audit the loss from quasipolynomial sources.
- [Cubic compilation at exponential width](wide-cubic-ordered-compiler.md) gives PSPACE-complete endpoints and forced labels over all finite fields, including odd fields where the polynomial-width cubic product is tractable. [Lean carry](WideCubicCarry.lean) · [Lean factor schedule](SuccinctRectangularFactors.lean)

## Arbitrary accepting residues and full wide cubic rank

- [Arbitrary accepting residues](arbitrary-residue-cut-lower.md) gives exponential exact lower bounds and inverse-polynomial probe error when all but one prime component have bounded raw degree. [Hamming slice in Lean](PrimePowerHammingSlice.lean)
- [Equality rank bound](crt-equality-rank.md) works when the frozen degree grows logarithmically. [Unrestricted modulo six](unrestricted-mod-six-cut-floor.md) gives a nearly quadratic gate bound for full generalized modular bottoms and arbitrary top masks.
- [Zero-test recoding](periodic-mask-weak-degree.md) characterizes when a periodic weight mask has bounded degree as a polynomial zero test over a fixed ring. [Prime-power sphere in Lean](ModularSphereWeights.lean)
- [Full wide cubic rank](joint-cubic-wide-rank.md) gives PSPACE-completeness of rank two versus three and of safe forced labels at fixed full rank two, over every fixed finite field. [Lean arithmetic](WideCubicRank.lean)

## Accepting-set classification and joint modular support

- [Checkerboard-free top masks](robust-crt-mask-lower.md) give exponential two-layer cut lower bounds over bounded-weight symmetric bottoms, and inverse-power error estimates. Of the 64 masks modulo six, 46 satisfy the criterion. Periodic bottom gates give exact normalization of the remaining masks to a single XOR predicate. [Lean fibre bound](CRTMaskFibres.lean) · [Lean normalization](ModSixMaskNormalization.lean)
- [Coprime-channel normal form](coprime-channel-normal-form.md) separates the prime components of any fixed depth-two modular basis with polynomial overhead. An isolated common support of two character sums is equivalent to computing the one-party point indicator at modulus six.
- [Rank-sensitive character bounds](joint-atom-rank-frontier.md) use the local linear dependencies of the other field. [Dense parity obstruction](ternary-merged-projection-barrier.md) rules out reducing their degree on all large signed merged projections.
- [Odd-degree clock reflection](odd-degree-clock-reflection.md) supplies a full-chain cubic reset in a reflected sector. [Lean identities](CubicReflection.lean)

## Cross-characteristic atoms and the alternating mask

- [Observation fibres](observation-fibre-cut-lower.md) give a matrix-rank bound for every residue mask. In the alternating MOD₆ case, a single dense direction in either observation kernel forces exponentially many gates. The [Lean cover theorem](CrossOrderProbes.lean) bounds atomic sparsity whenever a radial sum has a parameter outside the atom alphabet.
- [Translations and row separation](canonical-xor-translations.md) treat the two operands jointly, including signed translations, a second derivative with full initial rank, and almost-coincident rows. The examples give barriers to short row relations and low affine rank of the projected derivatives.
- [Symmetry on a diagonal](symmetric-modular-channel.md) forces exponentially many gates for an arbitrary accepting set under that channel symmetry. The same probe theorem handles a singleton in the alternating-mask case. A symmetric ternary support gives a stretched-exponential bound for the common-singleton problem.
- [Near-minimum ternary rank](near-minimal-ternary-rank.md) excludes polynomial-size alternating-mask circuits when the joint span of the binary channel's ternary frequencies has rank at most \(n+n^{1-\eta}\) for any fixed \(\eta>0\). A kernel argument first finds a restriction with independent pair swaps, which then allows a diagonal restriction of bounded native degree in the other channel.

## Quantitative swap restriction and cubic phase rigidity

- [Quantitative near-minimum rank](near-minimal-ternary-rank.md) raises the bound to \(\exp(\Omega((\log n)^2))\). Products of ternary atoms preserve the atom alphabet, so the bounded-degree-component argument allows degree proportional to \(\log n\) on the diagonal.
- [Cubic phase rigidity](wide-cubic-phase-rigidity.md) classifies all upper modes over odd fields when one raw phase pair uses the ordinary wide upper rows. Even mixed-mode sweeps cannot take the minimum start to upper word one at a complete right-block exit. [Four-bit table replay](local_rigidity.py) · [Lean and native axiom audit](wide-cubic-phase-rows-audit.log)

## Arbitrary accepting sets, short row relations and reflected packets

- [Periodic inner-product lower bound](periodic-inner-product-rank-floor.md) gives \(\Omega(n^2/\log n)\) gates for every top accepting set modulo \(2p^e\) with fixed modular observations at the bottom. It also gives a uniform error floor and an \(\Omega(n^{3/2}/\log^{3/2}n)\) gate bound for bounded-weight single integer observations with arbitrary count functions. [Lean short signed relation](ShortRowCancellation.lean) · [Lean separating probe](CrossOrderProbes.lean)
- [Three-party split rank](three-party-periodic-split-rank.md) has the same cancellation obstruction with two different tensor flattenings. [Shared modular product rank](shared-modular-product-rank.md) gives an exact rank-product example in the same gate basis.
- [Four-point constraints](parallelogram-channel-lower.md) use one frequency cell of the preactivation, including with full affine ranks on both operands. [Dense translation readout](dense-shift-block-readout.md) extends this to higher-dimensional shift spaces and [arbitrary accepting sets](dense-shift-accepting-sets.md). [Lean residue patterns](ParallelogramResidues.lean)
- [Reflected-packet interval cuts](reflected-packet-hull-cut.md) give a polynomial uniform cut for exact full rank one in the ordinary and reflected wide-packet model, including mixed phases. It uses just the extremal trajectories, which admit local evaluation. [Lean hull](PacketEndpointHull.lean) · [Lean state induction](PacketSwitchState.lean)

## Quadratic modular lower bounds and a limit of literal cubic resets

- [Quadratic modular phase lower bound](quadratic-modular-phase-lower.md) gives \(\Omega(n^2)\) fixed-modulus bottom gates for modular inner product with the mod-seven accepting set \(\{3,5,6\}\), even with \(1\%\) uniform Boolean error and arbitrary accepting sets modulo six. On fixed-width rank-one words this separates \(O(n)\)-gate transition decoders from every coherent cut in the specified basis. [Lean phase image](ModularPhaseProbes.lean) · [Lean Boolean fibre count](BooleanAffineFibers.lean) · [Lean close pairs](HammingClosePairs.lean)
- [Dense modular probes](dense-modular-cut-probes.md) give a four-state rank-one graph with \(1/16\) of its nonterminal addresses forced by the same hard function. The degree-fourteen decoder is over \(\mathbb F_7\) for the modulus-six lower bound.
- [Quadratic ternary residue on a binary kernel](kernel-marked-merged-zero-bound.md) gives an exponential AND lower bound for generalized MOD₆ bottom gates when the binary normals seen by the ternary preactivation have rank at most \((1/15-\epsilon)n\). The result allows dense normals. [Affine freezing thresholds](affine-freezing-threshold.md) give conditions for the grouping equations and sharp linear-density thresholds for random parity rows.
- [Static spatial quadratic part](static-spatial-quadratic-cubic.md) gives a polynomial-time endpoint and coherent cut algorithm in odd characteristic with clock-dependent quadratic coefficients on state-linear terms. A leading half of literal constant resets falls in this tractable regime. [Lean Boolean clock coefficients and reachable spans](BooleanClockQuadratic.lean)

## Arithmetic witness extraction and broader modular lower bounds

- [Minimum Boolean witnesses](minimal-witness-arithmetic-lift.md) give an arithmetic circuit extraction of the permanent or Hamiltonian-cycle polynomial when the decision lift has formal minimum support and only a few distinct repeated variables on its minimum supports. The polynomial-size product of row and column sums shows why the repetition condition matters. [Lean finite extraction](WitnessMultiplicity.lean)
- [One-bit padding](padded-phase-periodic-lower.md) gives a quadratic bound for every nonconstant periodic mask at a fixed period coprime to six, with arbitrary MOD₆ accepting masks and an inverse-polynomial uniform error floor. Complementary rows permit constant error. Near matches are counted over the full residue ring.
- [Exact kernel phase probes](exact-kernel-phase-probes.md) give exponential AND bounds in both channels for families of dense full-rank normals. Repeated linear codes show the gain over raw rank and raw matroid estimates. [Lean translated covers](KernelProbeProfile.lean)
- [Marked domains](marked-domain-periodic-cuts.md) give exponential exact periodic bounds when one channel agrees with a bounded-degree polynomial on a domain with a cheap indicator, including examples with globally full ranks. [Lean switch induction](MarkedDomainSteering.lean)
- [Triangular two-fibre cubic words](odd-cubic-two-fibre-cuts.md) over odd fields have polynomial exact cuts even with variable spatial quadratic parts. [Bounded-fibre radix bands](odd-field-radix-bands.md) place a larger block-triangular class in a fixed level of the counting hierarchy and isolate its non-dyadic divisors. [Lean radix identities](OrderedRadixBand.lean)

## Repeated inputs, arithmetic witness extraction and radix trajectories

- [Treewidth of coherent cuts with repeated inputs](repeated-input-separator-cuts.md) constructs rank-two cubic and rank-one quartic four-state words. It proves linear treewidth and quadratic planar size with a fixed bound on physical input copies. The bound tolerates constant error and extends to average occurrence budgets, giving a superlinear planar lower bound with unrestricted duplication. Lean verifies the component-color count and the four-state transitions.
- [Exact arithmetic decision lifts](exact-sound-decision-lifts.md) constructs formally sound exact polynomial-size decision lifts whose normalized minimum witness layers are hard. [Row conditioning](witness-boundary-normalization.md) gives a positive normalization result when shared row contexts stay small. [Proof-tree corrections](branching-program-witness-lift.md) bound extraction by the number of distinct contradictory or reread positive labels, and the [coordinate-evaluation lower bound](coordinate-evaluation-normalizer-barrier.md) treats a restricted black-box normalization method.
- [Compact radix trajectories](compact-radix-trajectories.md) gives deterministic polynomial-time computation at exponential horizons under fixed fibre and block-width promises, with a [polynomial-time test of the promises](odd-fibre-promise-recognition.md). The [full-span retention result](full-span-retaining-cubic.md) covers a class with unbounded fibres. [Prime-degree radix bands](constant-prime-radix-bands.md) give a fixed polynomial-hierarchy upper bound, and [wide cubic diagonal rigidity](wide-cubic-diagonal-rigidity.md) constrains the possible placement of the clocks in a local four-row construction.

## Dense quartic probes and robust planar circuit lower bounds

- [Masked field products](field-mask-planar-cuts.md) give an \(\Omega(N\log^2N)\) planar lower bound with unrestricted input duplication and arbitrary-weight threshold gates. Below that size the uniform forced probes have exponentially small correlation. [Dense quartic transfer](dense-quartic-witness-probes.md) preserves this bound with sixteen states and full rank two, with a linear-size ordinary cut in the displayed address length. Lean checks the masked box identity and the two forcing witnesses.
- [Adaptive quantile comparisons](weighted-threshold-cut-separators.md) extend the fixed-copy linear treewidth lower bound to arbitrary real thresholds, unbounded single-residue tests and gates of bounded partition sign rank. The bound includes exponentially small probe correlation below a linear width. Lean checks the one-round continuation bound and the adaptive concentration inequality.
- [Universal witness support](universal-witness-support-and-square-probes.md) gives an integer decision lift correct on the Boolean cube of every field, with witness recovery over arbitrary field inputs and positivity exactly on positive supports over ordered fields. Recovering the squared permanent via regular postprocessing of rescaled square probes requires \(n!\) probes. Lean checks the bucket identities, the sign invariant and the Gram rank bound.
- [Nonspanning cubic retention](low-codimension-retaining-cubic.md) gives polynomial trajectories with adjacent pivots and with a menu of guaranteed pivots, and an unconditional result for triangular joint-quadratic words in odd characteristic. The main finite rule forgets the suffix after enough simultaneous strict reset slots. The [earlier full-span example](full-span-retaining-cubic.md) uses a corrected triangular upper transition.

## Exact algebraic tests for witnesses and triangular cubic trajectories

- [Optimal support detectors](optimal-matching-support-detectors.md) prove that \((n-1)^2+1\) polynomial outputs are necessary and sufficient to detect a perfect matching in arbitrary field-valued \(n\times n\) support, over every extension of the coefficient field. Products of conjugate determinants attain the optimum over finite fields in polynomial size. The same lower bound holds for adaptive algebraic zero tests. Lean checks gauge invariance and the conjugate transversal identity.
- [Mixed and singular determinant probes](mixed-and-singular-permanent-probes.md) give an exponential lower bound for regular extraction of the squared permanent even with independent determinant scalings. General rational extraction from matching monomial probes uses exactly \((n-1)^2+1\) values, with a probe-count tradeoff in the denominator degree. Lean checks the tensor rank bound and the cancellation formula.
- [Affine scan witness enumeration](affine-scan-witness-enumerator.md) gives a counting circuit from a checkable bound on shared syndrome rank and the number of scan intervals per subtree. A doubled certificate checks uniqueness, and bounded ambiguity is removed without division. A two-pass scan shows why tracking the intervals is essential. Lean checks the weighted syndrome gluing.
- [Triangular cubic trajectories over odd fields](triangular-odd-cubic-trajectories.md) gives deterministic polynomial-time endpoints, rank-one testing and canonical suffix cuts without a fibre, rank or retention-guard bound. The cap-two nesting argument gives at most six possible lower pivot positions and a constant number of components.

## Bounded-width triangular blocks and exact image rank

- [Cubic trajectories with fixed-width blocks](block-triangular-odd-cubic-trajectories.md) compute exact endpoints and a coherent cut in polynomial time over fixed odd fields. A bounded set of raw bits determines activity. This gives either bounded fibres on a current component or a simultaneous strict suffix reset, even with mixed block widths. [Activity Lean](OrderedBlockActivity.lean) · [Activity audit](ordered-block-activity-audit.log) · [Suffix Lean](BlockSuffixForgetting.lean) · [Suffix audit](block-suffix-forgetting-audit.log)
- [Bounded local dependence](junta-block-trajectories.md) gives polynomial endpoints for explicit bounded-variable output rows in any characteristic. Pinning a bounded set of blocks preserves the dyadic potential argument on the remaining raw subcube. For fixed odd characteristic \(p\), the argument also covers joint polynomial degree at most \(p-1\).
- [Exact rank of triangular retractions](idempotent-triangular-rank.md) gives a rank increment for arbitrary finite local alphabets. A single cubic retraction on fixed-width blocks has polynomial-time exact rank. For words of bit-triangular idempotent letters the joint-quadratic case has polynomial-time exact rank, and just two idempotent quadratic letters at joint cubic degree already encode a #P count. [Lean](IdempotentTriangularRank.lean) · [Audit](idempotent-triangular-rank-audit.log)

## Moving partitions and rightward dependence

- [Moving block boundaries](moving-block-boundaries.md) proves a common bounded-width partition for ordered words of fixed joint degree and fixed pointwise block width, in every characteristic. A truncated quadratic potential bounds open cuts in a letter; sharp low-degree clock support factors control their union on a full cube and on legal intervals. [Potential Lean](MovingBlockBoundaries.lean) · [Potential audit](moving-block-boundaries-audit.log) · [Suffix Lean](OrderedSuffixDifference.lean) · [Suffix audit](ordered-suffix-difference-audit.log)
- [Moving cubic width two](moving-width-two.md) improves the common-width bounds to the exact values three on a full clock cube, four on an initial or terminal interval, and five on an arbitrary legal interval. [Lean](MovingWidthTwo.lean) · [Audit](moving-width-two-audit.log)
- [One-bit lookahead](one-bit-lookahead-hardness.md) locates PSPACE-complete ordered cubic trajectories and exact-rank-two forced labels at unit rightward dependence. [Lean](WidePacketLookahead.lean) · [Audit](wide-packet-lookahead-audit.log)
- [Extremal lookahead over odd fields](odd-max-lookahead-modes.md) gives only twelve activation predicates using at most thirty-six input and clock bits for the two-bit dependencies of an ordered cubic word. The general fixed-degree proof uses signed equality systems and parity of weighted fibres. [Lean](OddExtremalLookahead.lean) · [Audit](odd-extremal-lookahead-audit.log)
- [Static stabilization](static-lookahead-stabilization.md) gives the sharp \(s(s+1)/2\) iteration bound for one ordered letter with unit lookahead and an exponential example for two-bit lookahead.
