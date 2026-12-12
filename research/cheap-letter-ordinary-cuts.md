# Ordinary cut circuits with small letter OBDDs

Let an ordered layered graph on \(m\) states have a singleton start,
forbidden terminal states, and a safe trajectory. The binary layer
index has \(a\) bits. The full transition at each layer is given by
an explicit finite-output OBDD of size \(s\) in any one variable
order. The graph description also gives the horizon and the endpoints.
The cut is an ordinary Boolean circuit with inputs the layer and state.

- With three states, every such graph has a cut of size polynomial in
  its description. One \(O(a+1)\)-bit threshold suffices as advice.
  A uniform polynomial-time cut compiler for all supplied safe
  three-state graphs implies \(\mathsf P=\mathsf{NP}\), already
  for reverse-order letter OBDDs.
- With four states, every \(\Delta_2^P\) language has a uniform
  family of one safe graph per input length, with polynomial-size
  reverse-order letter OBDDs and a read-once address restriction
  computing the language in every cut. A polynomial ordinary
  circuit bound for all such graphs is equivalent to
  \(\mathsf{NP}\subseteq\mathsf{P/poly}\).

## Nearest nonidentity positions are polynomial-time queries

Fix any bits of the numerical index. Whether a nonidentity letter
occurs with those bits fixed is a reachability query to the
corresponding terminals of the restricted OBDD. Matching the
numerical bit order of the indices is unnecessary for this
query. An interval of indices is the disjoint union of at most
\(2a+1\) dyadic intervals, each specified by a most-significant
prefix. Hence occurrence in any interval is polynomial-time.
A binary search finds the first or last occurrence and reads
its letter in polynomial time.

## Three states and one threshold

Let \(t_*\) be the largest layer whose suffix product has rank
one, with a separate flag if no suffix does. For a suffix of
rank one the unique terminal image is the same as the actual
terminal state, which is allowed. Thus it is safe to include
every state through layer \(t_*\).

At the next layer start with the whole image of the transition
out of \(t_*\), then take ordinary forward reachability. The
image includes all outgoing edges from the previous cut layer
and reaches only that allowed terminal state. With no rank-one
suffix, use forward reachability from the original start.
Every interval in the resulting right segment has rank at
least two, since its product cannot have smaller rank than
the whole right segment. Consequently every nonidentity letter
in that segment has rank exactly two, and neighboring
nonidentity letters preserve both track ordinals. The product
up to a queried layer is the first nonidentity letter's
kernel classification followed by the last one's outputs.
If there is no such letter the product is the identity.
The queries above therefore give polynomial-time evaluation with
one shared threshold. Hardwiring that threshold and the graph
gives the claimed ordinary circuit. The finite suffix-cut
argument and the ordered rank normal form are checked separately.
[Suffix-cut Lean](OrderedSuffixRankCut.lean) · [Rank normal form](RankTrackCuts.lean)

The threshold need not be computed to obtain this existential
circuit bound. In fact uniform synthesis would decide SAT.
For a supplied SAT instance enumerate candidates encoding
a witness and a Boolean trace of the verifier. Each candidate
passes if all its individual gate and output checks succeed.
On the chain \(0<1<2\), start at 2 and forbid 0. The first pass
holds 0 fixed. In every candidate apply \(011\), then apply
\(022\) on each failed check and identity otherwise, then
apply \(002\). This sends state 2 to 0 exactly on a valid
candidate. Probe state 0 after the pass. The second pass
holds 2 fixed. In each candidate use \(112\), then \(002\)
on failures, then \(022\). This sends probe state 0 to 2
exactly on a valid candidate. The actual trajectory finishes
at 2 in either case, and every cut at the probe gives the
SAT bit. The address layout uses a low field for the selected
check, so the same local-gate construction as below gives a
polynomial-size reverse-order OBDD. This reduction makes an
individual graph from each SAT instance.
[Lean check of both conditional writes](ThreeStateWitnessCut.lean)

## Four states and the last valid row

Use the last-qualifying-label problem in the
[ordered replay reduction](ordered-rank-replays.md) at its
deterministic-row level. For each language in \(\Delta_2^P\)
there is a polynomial-time row test \(V(x,u)\) and a
designated label bit of \(u\) such that the last valid row
gives the answer. Place the oracle replies first in the row
and prefer positive replies. Require NP certificates for
each proposed positive reply and check the proposed run.
The first differing reply of any other valid transcript
must be a negative reply where the actual reply is positive.
Thus the lexicographically greatest valid reply prefix is
the actual sequence of replies. The output bit and the
certificates occupy the remaining fields.

Append the values of every gate in a bounded-fan-in circuit
for \(V\). A row qualifies exactly when all local gate
equalities and the output constraint hold. Each original
valid row has a unique accepting extension, so the
last-qualifying label is preserved. A selected check uses
a fixed bounded number of row bits and instance bits.

Use the finite four-state replay on these rows. The forward
pass traverses rows in increasing order and the reverse pass
traverses them in decreasing order. A positive answer forces
the probe by the actual trajectory. A negative answer sends
the probe through the suffix to the absorbing forbidden
state. The blocks concatenate across instances of a length
because the endpoints persist. The finite theorem allows
arbitrary row labels and check lists.
[Lean replay theorem](OrderedReplayProbe.lean)

From low to high the address fields are two macro-slot bits,
a padded check index, two row-phase bits, the physical row,
one pass bit, and the instance bits. Use a high bit for the
terminal layer. Initialization, commitment and exposure use
fixed slots. During checks a macro is enabled exactly on
failure of the selected gate condition. Pad short macros and
unused slots with the identity. Complement the physical row
in the reverse pass. The terminal macros fit in a spare
phase of the last row in their pass. The probe is the start
of the reverse pass at state 1. Its address fixes all
non-instance fields, giving a read-once restriction.

The reverse-order diagram first reads the slot, check and
row-phase bits. Once they select a check, the diagram needs
only the label and a bounded number of row bits before
reading the pass flag. It complements those bits during the
reverse pass. Then it reads the selected instance bits.
Address tests for end-of-pass macros only need to recognize
whether the physical row is all ones. For \(M\) gates and
\(p\) bits in the row the diagram has polynomial size,
and the address length is
\(a=n+p+\lceil\log_2 M\rceil+O(1)\).

## Ordinary circuit consequences

The four-state construction implies that polynomial-size
cut circuits for the whole class put every \(\Delta_2^P\)
language, including SAT, in \(\mathsf{P/poly}\). Fix the
graph at length \(n\) and apply its one address restriction
to the cut circuit.

Conversely, for each fixed width the trajectory problem is
in the polynomial hierarchy.
[Rank-based trajectory evaluator](ordered-rank-upper.md)
If \(\mathsf{NP}\subseteq\mathsf{P/poly}\), every level of
the hierarchy is in \(\mathsf{P/poly}\). Replace each inner
SAT call by an advised circuit for the polynomial range
of query sizes. An outer existential quantifier over the
resulting verifier gives another SAT instance, with the
inner circuit hardwired. Induction gives the claim, using
closure under complement and deterministic simulation.
Hardwire the graph into the trajectory circuit and compare
with the queried state. If \(\mathsf P=\mathsf{NP}\), the
trajectory evaluator is uniform polynomial time and can
be compiled for a supplied graph. This also proves the
converse for uniform three-state synthesis.
