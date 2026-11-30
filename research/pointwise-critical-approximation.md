# The pointwise error threshold at the critical NOT budget

Fix \(N+1=2^{r+1}\). A randomized synthesis algorithm takes an explicit
gate list and returns a deterministic gate list on \(N\) inputs with at
most \(r\) NOT gates. Pointwise error \(\epsilon\) means that for each
fixed required input the probability of returning a circuit that answers
incorrectly there is at most \(\epsilon\). The seed can be shared across
evaluations of the returned circuit.

**Threshold.** Every ordinary Boolean circuit has an unconditional
polynomial-time randomized compiler with pointwise error at most
\(1/(N+1)\). This bound is sharp for every total target that has no exact
implementation within the NOT budget, even if the randomized circuit
size is unrestricted. For the always-feasible two-checkpoint promises,
there is a polynomial-time randomized compiler with error at most
\(1/(N+2)\) if and only if \(RP=NP\). The analogous common polynomial
size bound for distributions of circuits is equivalent to
\(NP\subseteq P/\mathrm{poly}\).

## Achieving the threshold

Pick a weight \(k\) uniformly from \(0,\ldots,N\), using \(r+1\) random
bits. On that layer set \(f_k\) to the value opposite parity starting at
one. Keep the ordinary target \(f\) everywhere else. Each input is
changed only for its own weight, hence with probability at most
\(1/(N+1)\). The error is exactly that value at words where \(f\)
agrees with parity, and zero at the other words.

The cut \(c_k=[w\le\min(k,N-1)]\) is true at the bottom and false at the
top. Its only possible descending unit edge has one endpoint on the
erased layer. That endpoint disagrees with parity, so the edge is absent
from the parity graph. This gives a valid critical cut, including the
cases \(k=0,N\). An ordinary circuit for \(f_k\) costs the original \(g\)
gates plus \(O(N^2)\) for a weight test and its use. The cut costs
\(O(N^2)\). Apply the width-one generator for the critical cut to get
\(O(N^5+N^2g)\) output gates at most \(r\) of which are NOT. Its operations
write explicit gate lists in polynomial time.
[Layer theorem](SingleLayerApprox.lean) · [Gate generation](checkpoint-uniformity.md)

## Sharpness for infeasible total functions

At the critical arity a total function with no exact \(r\)-NOT circuit
has a fully alternating chain of \(N+1\) words. If either endpoint
already disagreed with parity, erasing that endpoint layer would keep
the function unchanged and give an exact circuit. With both endpoints
saturated, absence of a fully alternating chain would give a valid
critical cut and again an exact circuit.

The alternating chain has \(2^r\) drops from 1 to 0. Each deterministic
sample with at most \(r\) NOT gates has at most \(2^r-1\) drops on the
chain, so it errs at least once. Sum the pointwise error probabilities
over the chain to obtain at least one. Some word therefore has error
at least \(1/(N+1)\). This is also the critical-arity specialization of
Morizumi's probabilistic inversion lower bound. The Lean statement uses
arbitrary finite weights.
[Finite sharpness](CriticalPointwiseApprox.lean) · [Morizumi, Theorem 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1799-13.pdf)

## Below the threshold on the checkpoint promise

Pad the verifier data and witness widths to \(m\) with \(3m+1=2^r\).
For any positive starting width \(m_0\) such an \(m\) can be chosen in
\([m_0,4m_0]\) by taking the first sufficiently large width in the
sequence \(1,5,21,\ldots\), which obeys \(m\mapsto4m+1\).
Take \(N=6m+1\), the canonical critical padding for that width. The
pivot has weight \(3m=2^r-1\), which is odd.

For a data word \(z\) with exactly one viable witness type, read the
NOT input probes of a supplied circuit in topological order as an
integer \(R\) on the pivot word. Return the bit
\([R\ge 2^{r-1}]\). The finite proof shows that agreement on a set of
at most \(2^r=(N+1)/2\) required words already forces this bit.
For a left witness use a parity path from the bottom to the pivot.
For a right witness take the path from the pivot to the top and omit
the pivot. Its first edge goes from odd weight to even weight and
does not force a drop. All the required drops then occur in the
remaining tail. Monotonicity of the probe rank bounds the missing
pivot rank from above.
[Local extraction](LocalCheckpointExtraction.lean)

A union bound on these required words gives a wrong-bit probability
at most \(2^r\epsilon\). In particular, at
\(\epsilon=1/(N+2)\) the success probability is at least
\(1/2+1/(2(N+2))\). More generally an improvement by an inverse
polynomial fraction of \(1/(N+1)\) gives an inverse polynomial bias
above one half. There is no need to know the test set to evaluate the
bit. The set certifies the probability bound.
[Weighted error inequality](CheckpointPointwiseError.lean)

For a SAT instance, test two witness types at the next bit of the
current assignment prefix. In each query hardwire the prefix and use
ordinary verifiers that check the given formula and the prescribed
next bit. An exactly one-sided continuation forces the above bit.
If both continuations are viable, either bit maintains viability.
With fresh independent synthesis samples at each step, increase the
success probability by majority voting. For \(b\) assignment bits
and bias at least \(\delta/2\), \(O(b/\delta^2)\) samples at each step
suffice by Chebyshev's inequality and a union bound. Verify the final
assignment. The procedure accepts satisfiable inputs with probability
at least \(3/4\) and never accepts unsatisfiable inputs, proving
\(NP\subseteq RP\). This same implication holds for pointwise
compilers for feasible total functions. With a hardwired prefix,
exactly one viable branch makes the two verifier languages globally
disjoint, and their total pair-parity function is feasible. On a
query with both branches viable, any reply or default bit suffices.

Conversely under \(RP=NP\), amplify the RP decider for the language of
pairs \((V,z)\) with an accepting witness. Unroll its polynomial
computation with a sampled random tape fixed in the gate list,
obtaining a circuit \(d\) whose per-word error is at most
\(1/(N+2)\). Mask the verifiers to \(V\land d\) and \(W\land\neg d\).
For every tape these are disjoint and the width-one compiler gives an
admissible \(r\)-NOT circuit for their total pair-parity function.
Whenever \(d(z)\) is correct it agrees on all required words with
decoded data \(z\). Away from the two weights it agrees on every
tape. Thus it meets the pointwise promise.
[Masked compilation](CheckpointWidthOne.lean)

The nonuniform direction fixes samples in a different order. For a
fixed verifier pair, choose polynomially many independent
polynomial-size sample circuits and take a majority of their
extracted bits. An exponential concentration bound and a union
bound over the at most \(2^m\) data words give one list of samples
that works for every forced branch. Evaluating the NOT probes
and taking a majority are polynomial-size ordinary circuits.
Apply this to each prefix position of a polynomial-size witness
verifier family. The ordinary selector decides its NP language,
so a common polynomial sample size bound implies
\(NP\subseteq P/\mathrm{poly}\). The reverse implication already
gives exact polynomial-size completions. The asymptotic
randomized and nonuniform arguments use the finite Lean
statements above as their extraction and compilation steps.
[Exact nonuniform equivalence](NPCheckpointEquivalence.lean)
