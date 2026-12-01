# Oracle readout from critical parity cuts

A word \(X\) in the \(N\)-cube is a parity vertex when
\(f(X)=1\) at even weight and \(f(X)=0\) at odd weight. A parity
edge adds one coordinate and has two parity vertices. A critical
cut \(c\) has \(c(0)=1\), \(c(1^N)=0\), and is forward closed
on the parity edges. At \(N=6(2^t-1)-1\) and \(f(0)=1\) these
are the cuts obtained from calibrated triples. The admissibility
condition is absence of a parity path from zero to the top.
[Cut characterization](CriticalParityPath.lean) · [Circuit-size transfers](ParityCutEquivalence.lean)

## What a cut can answer

For lists of marked true and false words, include zero among the
true marks and the top among the false marks. A cut realizes the
marks exactly when no true mark reaches any false mark.
Reachability includes paths of length zero. This handles repeated
queries as well as the endpoints. Necessity is forward closure.
For sufficiency take the forward closure of all true marks.
Lean verifies the criterion for arbitrary sets of marks.
[Extension theorem](ParityCutProbeExtension.lean)

Fix a deterministic readout with access to a cut as a Boolean
oracle. Its finite decision tree can read adaptively. Every leaf
records the queried words and their answers. A bit \(b\) is
forced, meaning every critical cut makes the readout return \(b\),
exactly when every transcript ending in \(\neg b\) has a path
from a true mark to a false mark. Every nontrivial path has at
most \(N\) edges, so each obstruction uses at most \(N+1\) words.
A depth-\(k\) readout has at most \(2^k\) such transcripts.
[Lean transcript and count lemmas](ParityCutQueryTree.lean)

For a readout monotone in its entire oracle, there is an alternative
certificate with at most \(k\) paths, even for adaptive queries.
The minimum cut is the set reachable from zero. If the outcome
is forced to 1, run the readout on that cut. Store the transcript
and a bottom path to each true answer. The oracle which answers
true only at those recorded marks follows that transcript and
is below every valid cut, so monotonicity forces 1. Dually the
maximum cut is the complement of the vertices that reach the top.
For forced 0 record only paths from false answers to the top.
The monotonicity assumption is on all Boolean oracles, including
the reconstructed oracles on these finite lists.
[Lean extremal certificates](MonotoneCutReadout.lean)

## Disjoint NP pairs and the boundary of short readout

Consider any promise problem with positive and negative input
sets \(Q_1,Q_0\). A uniform reduction constructs a polynomial-size
ordinary target and a polynomial-time oracle readout on each input.
Require the target to be admissible on *every* input, including
inputs outside \(Q_1\cup Q_0\). Require the readout to return the
promised answer on \(Q_1\cup Q_0\) for every valid cut.

If the readout uses \(O(\log |x|)\) adaptive cut queries, the two
languages of forced outcomes are disjoint NP sets extending
\(Q_1,Q_0\). Enumerate the entire query tree in polynomial time
and verify one path for each wrong leaf. The same conclusion
holds for polynomial-query readouts monotone on all oracles.
A transcript and its paths give a polynomial witness, and
simulating the readout on the reconstructed oracle verifies
it. Here monotonicity and admissibility are conditions on the
reduction, so the witness verifier need not decide them.

Conversely suppose \(Q_1,Q_0\) extend to disjoint NP languages.
Use their witness verifiers as \(V,W\) in one total pair-parity
target for each input length. Pad the data and witness ports
to the same positive width, then pad the cube to the critical
arity. No full path exists because the languages are disjoint.
For input \(z\) read the cut on \(\operatorname{pivotWord}(p,z)\).
A \(V\)-witness forces a bottom path and a \(W\)-witness forces a
top path. One query suffices. This equivalence applies to
polynomial-size circuits with advice if the ordinary reduction
and verifier descriptions are given by polynomial advice.
[Checkpoint witness paths](CriticalPairPaths.lean)

For xSAT, the promise is that exactly one of two input formulas
is satisfiable. A disjoint NP pair extending both promised
outcomes would be NP-hard under the separator notion of
Even, Selman and Yacobi. Every separator solves SAT by letting
it select the next viable bit of a witness, with an arbitrary
answer allowed when both bits continue. The completed word
is checked by the original formula. Thus a globally admissible
log-query or monotone readout for this uniform task would
produce an NP-hard disjoint NP pair. This is the type of pair
excluded by the Even–Selman–Yacobi conjecture. The earlier
adaptive synthesis reduction used descriptions that can be
outside the promise when both branches continue.
[Even, Selman and Yacobi, 1984](https://doi.org/10.1016/S0019-9958(84)80056-X) · [Glasser, Selman, Sengupta and Zhang, Disjoint NP-Pairs](https://epubs.siam.org/doi/abs/10.1137/S0097539703425848) · [Earlier synthesis reduction](total-uniform-third-synthesis.md)

A stronger selector that certifies exactly one viable branch whenever
either branch is viable already gives \(\mathrm{coNP}\subseteq
\mathrm{NP/poly}\). To see this, compare two equal-length formula
codes in a fixed input order, using the selector on their tagged
disjunction. Among satisfiable formulas these comparisons form a
tournament. Choose \(O(n)\) satisfiable anchors at length \(n\) so
every nonanchor satisfiable formula wins against at least one
anchor. Such anchors exist by greedily taking a vertex beaten
by at least half of the remaining vertices in each residual
tournament. With the anchors as advice, certify an unsatisfiable
formula by furnishing a certificate that each anchor wins.
A satisfiable nonanchor lacks a certificate for at least one
comparison. This uses coverage on both-viable pairs, which the
forced-answer requirement for xSAT leaves unconstrained.
[Related isolation bounds, Dell et al.](https://www2.cs.sfu.ca/~kabanets/papers/DKMW-ccc.pdf)

## Polynomial adaptive readout reaches the second level

For an arbitrary polynomial-time readout, forced 1 lies in
\(\Pi_2^P\). Universally quantify a sequence of cut-answer
bits and simulate the readout. A run ending in 0 must have
an existential path contradicting its marks. This also works
on all descriptions if admissibility is required explicitly,
because absence of a complete parity path is in coNP.

There is a matching reduction from \(\forall z\,\exists u\,V(z,u)\)
using two rounds of cut access. Use \(f=\operatorname{pairParity}
(p,V,0)\). It always has a cut and has polynomial-size lists
for the calibrated triple. For each data bit choose one
neutral probe on the middle layer with a distinct one-hot data
word. Compared with a usual pivot, clear the first positive
witness pair and set the first negative witness pair. It keeps
weight \(3m\) and remains a parity vertex. It has no bottom path
because a predecessor at weight \(2m\) would need one set rail
in that missing positive pair. It has no top path because all
of weight \(4m\) is outside the parity graph. These probes
are different from every usual pivot. All the probes and
possible final queries have the same weight \(3m\).

The first round reads the neutral probes, forming a word \(z\).
The second reads the usual pivot for \(z\). If every \(z\) has
a witness, every cut returns 1. If \(z\) has no witness, its
pivot has no bottom path and can be marked false. On a single
weight layer there is no path between distinct words, so
the extension criterion allows that false pivot together with
the neutral probes marked by \(z\). This cut makes the readout
return 0. After padding to equal positive data and witness
width, this is a polynomial-time reduction from quantified
circuit satisfiability. [Lean middle-layer reduction](NeutralMiddleReadout.lean)

Even the false quantified instance has a small countercut.
For a witnessless \(z\), the separator \([z'\ne z]\) gives an
ordinary base cut with a false pivot at \(z\). For each neutral
probe \(U\) to be made true, add \(\{X:U\le X,\ |X|<4m\}\).
This set is forward closed on parity edges. For each neutral
probe \(U\) to be made false, subtract
\(\{X:X\le U,\ |X|>2m\}\). This set is backward closed
because the missing witness pair excludes all its immediate
parity predecessors at \(2m\). Same-layer incomparability
protects the pivot and the other marks. The cones use only
comparisons with constants and weight thresholds, so the
countercut has polynomial size. The upper bound and complexity
reductions in this note are gate-list arguments.

The canonical Fischer implementation of the triple compiler
also preserves cut values on parity vertices under rank
extraction. Let \(S\) be the monotone score of the cut and
\(A=\lfloor S/2\rfloor+[S>1]\). For each shift \(j\) the lower
rounded rank is \(\lfloor(A+j)/3\rfloor\). The sorted inverter
reads its binary digits in order, since the middle threshold
is its high bit and the recursive thresholds encode the
remainder. The three ranks sum to \(A\), so subtracting one
with saturation gives \(\lfloor S/2\rfloor\). The extracted
cut agrees with the original on the parity vertices that are
queried. In particular the small countercuts have small
triples realizing the same readout. [Rounding and inverter budget](TripleRankRound.lean) · [Rank extraction](CalibratedTripleCut.lean)

## A quantitative obstruction to local verifier reductions

There are two \(W\)-element branches of a black-box witness
relation. Fix a deterministic construction on a cube of
dimension \(N\). Evaluating a parity-vertex predicate makes at
most \(q\) queries to the witness relation. The decoder makes
at most \(k\) adaptive cut queries and \(r\) direct witness
queries. Require the target to admit a cut for each singleton
oracle and for every oracle with one witness on each branch.
On a singleton oracle every cut must give the branch of the
unique witness.

For a singleton on one branch, record the direct-witness
queries on every cut-answer transcript. For each wrong leaf
also record the oracle queries used to evaluate vertices along
one contradictory path. This records at most
\[
S=2^k\bigl(r+(N+1)q\bigr)
\]
witness positions. Adding an opposite-branch witness outside
the recorded positions preserves the entire cut-query tree
and all the recorded obstructions. Its answer therefore
remains forced. Across the \(W^2\) choices of two opposite
witnesses, at most \(2WS\) pairs hit a recorded position in
either direction. If \(W>2S\), some two-witness world preserves
two incompatible forced outcomes despite admitting a cut.
Thus any such local reduction needs \(2S\ge W\). [Lean counting step](StableCutReadout.lean)

If the decoder is monotone in the complete cut oracle in
every world, use a single reconstructed extreme transcript.
Direct observations and at most \(k\) paths give the stronger
necessary bound \(2(r+k(N+1)q)\ge W\). In particular, for
\(W=2^b\) and polynomial \(r,N,q\), an arbitrary adaptive
decoder needs at least \(b-O(\log b)\) cut queries. No
polynomial-query monotone decoder meets the hypotheses.
The argument concerns black-box verifier access and a
fixed dimension and readout procedure. Reading a source
gate list can expose additional information.

One may instead pose the nonuniform *compilation* problem,
with a polynomial-size transducer circuit mapping each
admissible description to the entire triple. The adaptive
prefix search then implies \(NP\subseteq P/\mathrm{poly}\)
by unrolling the search with the transducer as a circuit
subroutine. Conversely under that containment the universal
NP language of score thresholds has polynomial circuit
lists. Give those lists as advice and specialize their
fixed description and threshold ports when writing the
width-one compiler. This proves the converse for a
polynomial-size transducer. Per-description existence of
small triples is a separate size assertion.
[Uniform construction and relevance of exact prefix queries](total-uniform-third-synthesis.md)
