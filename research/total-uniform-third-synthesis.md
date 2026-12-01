# The complexity of uniform calibrated one-third synthesis

The input is an ordinary topologically ordered Boolean gate list for a
total function \(f\) of arity \(N=6K-1\), where \(K=2^t-1>0\).
The encoding length counts the arity. The promise is \(f(0)=1\) and
fewer than \(3K\) ordered drops. On every promised description the
generator must output three explicit gate lists. Each may use at most
\(t\) NOT gates. All three must be correct at zero and at least two
must be correct at every word. Outside the promise the output is free.
If the time bound holds only on promised descriptions, the reductions
below impose a fixed polynomial cutoff dominating that bound.

**Deterministic polynomial-time synthesis is equivalent to \(P=NP\).**
**Randomized polynomial-time synthesis with probability at least
\(2/3\) of producing an entirely correct triple is equivalent to \(NP=RP\).**
The complexity arguments below use finite Lean theorems for feasibility,
compilation and extraction. The proof of the class equivalences is
given at the gate-list level. [Finite feasibility](PromisedThirdCompiler.lean)

## CircuitSAT search calls

Let \(G\) be a circuit on \(b>0\) witness bits. A circuit on zero bits
can be evaluated directly. At a prefix \(u\) build
two verifiers \(V,W\) for witnesses that satisfy \(G\), extend \(u\)
and use respectively 1 and 0 for the next bit. Put \(m=\max(3,b)\).
The verifiers have \(m\) witness bits and \(m\) data bits. They ignore
the data and any extra witness bits. Take \(2^t\) to be the smallest
power of two strictly greater than \(m+1\), put \(K=2^t-1\), and set
\(N=6K-1\) and \(p=N-6m\). Then \(6m+5\le N\le12m+5\).
Use the total target
\(f=\mathrm{pairParity}(p,V,W)\). Its gate list has polynomial size
and is writable in polynomial time by composing the two verifiers
with parity, weight comparisons and one-hot decoding.
[Pair construction](CriticalPairPaths.lean) · [Circuit implementation](CriticalPairTransfer.lean)

At critical arity this target admits a triple exactly when the
verifier languages are disjoint. With both branches viable, the
target has a full chain of \(3K\) drops. With exactly one viable
branch, it is admissible. In that case a correct bit can be read
from the actual NOT transcript ranks \(R_j\) at one fixed word,
\(X=\mathrm{pivotWord}(p,0^m)\):
\[
\operatorname{bit}=\mathbf 1\!\left\{
\sum_{j=1}^{3} R_j(X)>\left\lfloor(3m+1)/2\right\rfloor\right\}.
\]
The left path requires this sum to be at least \(1+\lfloor(3m+1)/2\rfloor\)
when a 1 witness exists. The right path can still increase this
sum by its full drop count, so a 0 witness gives the opposite bound.
Lean verifies the selector for all \(m>0\).
[Feasibility for total verifier pairs](TotalThirdAdmissibility.lean) · [Single-word rank readout](TripleRankSumSelector.lean)

Run the generator at each prefix. Read the bit as above and use 0
for a timeout or a syntactically malformed list. Either bit keeps
the prefix viable when both choices are viable. Exactly one viable
choice gives a promised query, whose rank readout chooses it.
Check the completed assignment in \(G\). Hence a deterministic
polynomial-time generator implies \(P=NP\). For the randomized
generator take a majority of \(O(\log(b/\delta))\) independent
readouts at each step. At every viable prefix the conditional
probability of losing its only viable child is at most \(\delta/b\).
The final check guarantees one-sided error, proving \(NP=RP\).
This use of promise queries implements the classical self-reduction
by choosing a viable branch. [Even, Selman and Yacobi, 1984](https://doi.org/10.1016/S0019-9958(84)80056-X)

Every promised target used by this reduction has a polynomial-size
triple. Its two data-independent verifiers admit a constant separator,
which gives a critical cut and ordinary polynomial-size score
thresholds. The compiler applies with \(d=0\). The reduction
therefore applies even to a generator restricted to the promised
data-independent verifier pairs. For 3-CNF on \(b\) variables, it
makes \(b\) calls at \(N=O(b)\) on gate lists of polynomial size in
the formula length. A deterministic \(2^{o(N)}\operatorname{poly}(L)\)
generator on these promised lists, where \(L\) is the list length,
would give a \(2^{o(b)}\operatorname{poly}(|G|)\) 3-SAT algorithm.
[Cut from a separator](CriticalPairTransfer.lean) · [Score thresholds from a cut](CriticalScoreCompiler.lean)

## Constructing the lists

For an arbitrary admissible total input, use the path score at
\(d=0\). Its threshold language consists of tuples of the input
gate list, a word and an integer threshold. It is in NP by the
finite path certificate. Under \(P=NP\), unroll the polynomially
bounded threshold algorithm into a gate list for each of the
\(N\) thresholds, hardwiring the source gate list and the threshold
number. Each threshold has width one and can be made monotone by
the explicit band compilation. The three shifted roundings reduce
each output to monotone score thresholds and a Fischer inverter
for its sorted even thresholds. These steps write the lists by
copying finite gate blocks. [Threshold witnesses](PromisedWindowScore.lean) · [Width-one gate lists](checkpoint-uniformity.md) · [Finite rounding and NOT budget](TripleRankRound.lean) · [Fischer, 1975](https://doi.org/10.1007/3-540-07407-4_9)

If \(NP=RP\), for each threshold unroll
\(N+\lceil\log_2(N+1)\rceil+\lambda+1\) independent RP trials,
combine their outputs by OR and hardwire the sampled tapes. For
each pair of threshold and word a false negative has probability
at most \(2^{-N-\lceil\log_2(N+1)\rceil-\lambda-1}\).
There are at most \(N2^N\) such pairs. With probability at least
\(1-2^{-\lambda}\), the entire collection of lists is correct
simultaneously and the compiled triple satisfies the error profile
everywhere.
The construction and the list lengths are polynomial in the
input length and \(\lambda\).

## Recognizing the promise

Recognizing admissible total input descriptions is coNP-complete.
A wrong bottom bit can be checked directly. A violation of the
drop bound has a witness consisting of \(3K\) ordered pairs of
words. For hardness, use a CircuitSAT instance as both verifiers
and ignore the data bits. The two languages meet exactly if the
instance has a witness. The total target has \(3K\) drops in that
case and satisfies \(f(0)=1\) in both cases. This reduction has
the same linear bound on the target arity in terms of the number
of witness bits. [Full-chain characterization](TotalPairParityObstruction.lean)

The search reductions give a uniform time target for \(P\ne NP\).
The polynomial-size triples on their admissible queries explain
why those reductions alone give no lower bound on nonuniform size.
