With exactly five uncovered edges and twelve centers, the centers must be all twelve lines. The unique nonadmissible AND that fires first on the five edges must trigger on some singleton point and cannot trigger on a singleton line.

Each mixed cover has an unchosen vertex with three missing noncenter neighbors. Its singleton must fire the first AND and reach three distinct waiting centers. Accounting for the external unions and the repeated center slots bounds the number of pending positions. To attain three waiting centers, the singleton would have to reach enough raw positions to reproduce another vertex's raw support, which incorrectly accepts that vertex's neighbors.

With all line centers, four mixed attachments whose operands never trigger on a singleton cannot cover five missing edges. If a singleton line triggers, its attachments leave room for only one other group that can trigger the gate. Neither two singleton lines nor one line plus a point group can serve the five missing edges.

[Proof of the twelve-center restrictions](https://github.com/Fabnil/pequalnp-proofs/blob/462635ea5efe9a49a35d301a133bc479c7daf6c7/research/crown-bounds/first-star-five-cover.md)
