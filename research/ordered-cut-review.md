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
