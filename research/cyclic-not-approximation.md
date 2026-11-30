# Pointwise approximation at every NOT budget

Let \(N+1=2M=2^{r+1}\), let \(0\le t\le r\), and set \(K=2^t-1\).
The synthesis model takes an explicit ordinary gate list and samples an
explicit deterministic gate list with at most \(t\) NOT gates. The error
is measured at each fixed input over the sampled lists.

**The exact worst-case pointwise error is**
\[
\epsilon_0=\frac{M-K}{2M}=\frac12-\frac{2^t-1}{N+1}.
\]
There is a uniform polynomial-time compiler attaining this error for
every ordinary \(g\)-gate circuit using \(O(2^t(N^3+g))\) output gates.
Parity attains the lower bound even with no bound on total gate count.

## A cyclic block of retained weights

Choose a starting weight uniformly in \(0,\ldots,N\). Retain \(2K\)
consecutive weights in the cyclic order. At every other weight output the
same independent fair bit \(b\). The probability of overwriting any
fixed input is \((2M-2K)/(2M)\), and then its value changes with
probability one half. The exact finite error count is \(2M-2K\) among
\(4M\) equally weighted choices.
[Exact seed count](CyclicLevelCompression.lean)

To compile a sample, compress the overwritten intervals in the linear
order of weights. Give each retained weight its own level. If the
retained block crosses weight zero, the overwritten weights form one
interval, with compressed levels from \(0\) to \(2K\). Add one to
these levels to obtain a height \(H\). If the retained block stays
within the linear order, its two tails compress to the levels
\(0,2K+1\), treating missing tails as unused levels. Add \(b\) to
the compressed levels to obtain \(H\).

Write \(F\) for the sampled Boolean function. Set \(S=H\) when
\(H\bmod 2=F\) and \(S=H-1\) otherwise. Height zero has output zero,
so \(S\bmod 2=F\). The score \(S\) is monotone. At equal height,
comparable inputs have the same value, because they are either in an
erased interval or have the same Hamming weight and are identical.
At distinct heights the rounding by at most one preserves the
order. The top score is at most \(2K+1\). The only possible height
\(2K+2\) is the top tail when \(b=1\), and it rounds to \(2K+1\).

Each threshold \([S\ge j]\) is fixed below and above height \(j\).
At height \(j\), it tests whether \(F\) has the parity of \(j\).
The exceptional height either has constant \(F\) or occurs on a
single Hamming layer. A constant fiber uses a weight threshold.
For a single layer, compute complement rails using excluded-coordinate
weight tests and apply the two-rail monotone compilation. The
weight threshold tests and their gate lists are obtained by a counting
recurrence. A scan of \(0,\ldots,N\) determines each threshold and its
exceptional layer, so this does not require testing an arbitrary
circuit for monotonicity. The shared inverter on the even thresholds
uses \(t\) NOT gates and the odd/even threshold differences recover
\(S\bmod 2\). The Lean compiler supplies the common size bound.
[Compiled samples](CyclicApproxCompiler.lean) · [One-layer score compiler](CompressedHeightCompiler.lean) · [Explicit shared inverter](checkpoint-uniformity.md)

## Lower bound and extraction by a mean rank

On an increasing saturated chain, parity has \(M\) disjoint pairs
of consecutive vertices with outputs \(1,0\). Under pointwise
error at most \(\epsilon\), the expected number of pairs whose two
outputs are correct is at least \(M(1-2\epsilon)\). The transcript
rank of a sample with at most \(t\) NOT gates is monotone, increases
on each such pair, and is at most \(K\). Thus
\(M(1-2\epsilon)\le K\). Lean verifies this finite argument, which is
the parity instance of Morizumi's inversion bound.
[Lower bound](CyclicApproxLower.lean) · [Morizumi, Theorem 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1799-13.pdf)

Now use the verifier-pair promises with balanced padding
\(N=6m+1\) and \(M=3m+1=2^r\), at most a constant-factor
enlargement of the original verifier arity. A forced left branch
has a parity prefix ending at the pivot with \(M/2\) disjoint
drop pairs. A forced right branch has a parity suffix starting
at the successor of the odd-weight pivot, also with \(M/2\) pairs.
Every word on the respective path is required by the promise.
Write \(R_p\) for the sampled NOT probe rank at the pivot. The
intact pairs give the respective bounds
\[
  \mathbb E R_p\ \ge\ (1-2\epsilon)M/2,\qquad
  \mathbb E R_p\ \le\ K-(1-2\epsilon)M/2 .
\]
The first follows by counting rank increases before the pivot.
For the second, monotonicity carries the pivot rank to the even
successor and the suffix increases fit below \(K\). Therefore
the mean probe rank separates the two forced answers at \(K/2\)
whenever \(\epsilon<\epsilon_0\).
[Mean-rank extraction](CheckpointRankAverage.lean) · [Separation](CyclicApproxLower.lean)

## An equivalence below the threshold

For every polynomial-time selectable \(1\le t\le r\), on the balanced
verifier-pair promises a uniform polynomial-time randomized compiler
with error at most \(\epsilon_0-1/(4M^2)\) exists if and only if
\(RP=NP\). The analogous common polynomial size bound for circuit
distributions is equivalent to \(NP\subseteq P/\mathrm{poly}\).

For the forward direction, the mean-rank gap from \(K/2\) is at least
\(1/(4M)\). Estimate the mean with independent samples of integers in
\([0,K]\), so an inverse-polynomial additive error needs polynomially
many calls. For SAT, each adaptive query checks the two continuations
of the current viable prefix. If both are viable either answer works.
Amplify independently after fixing the current prefix and verify the
final assignment. This is an RP decision algorithm. In the nonuniform
setting, exponential concentration and a union bound over all data
words fix one polynomial-size list of samples per verifier pair.
The sum of ranks is computed by an ordinary polynomial-size circuit.
The prefix search therefore gives polynomial circuits for every NP
language with its fixed polynomial-size verifier family.
[Prefix search](SingleBranchSearch.lean) · [NP verifier families](NPWitnessFamily.lean)

For the reverse direction, the amplified RP witness-existence test
can be unrolled with a sampled random tape fixed in its gate list.
Use its output \(d\) to mask the verifiers with opposite choices.
Even for an incorrect tape the masked pair is disjoint and yields
a critical cut. Whenever \(d(z)\) is correct, the masked function
agrees with the promise at required words with data \(z\). Away
from the two checkpoints it always agrees with the promise.

The two endpoint values of a masked pair-parity function are one
and zero. Its monotone critical score has range \([1,N-1]\), since
the score equals one at the bottom and \(N-1\) at the top. Retarget
the cyclic compiler to these \(2(M-1)\) score levels. Their parity
already determines the masked function. The new thresholds are
thresholds of the old score, since the renumbering and rounding
are monotone in the old level. The old thresholds have uniformly
constructible width-one monotone circuits. Lean checks the compiled
budget and exact error when using these interior levels.
[Interior score construction](InteriorScoreApprox.lean)

Its error is
\(\epsilon_{\mathrm{int}}=(M-1-K)/(2(M-1))\), which improves
\(\epsilon_0\) by \(K/(2M(M-1))\ge1/(2M^2)\). Budget error
at most \(1/(8M^2)\) for the witness test and at most the same for
sampling the interior levels. For example, cap the rejection
sampler after four independent proposals from the \(2M\) uniform
levels for \(M\ge4\). Two of the \(2M\) possible proposals are out of
range, so the cap failure probability is at most \(M^{-4}\). Each legal
sample still gives a circuit with at most \(t\) NOT gates. In the
nonuniform direction a polynomial-size exact witness test follows
from \(NP\subseteq P/\mathrm{poly}\). It has zero error and needs
only the finite uniform mixture over the interior levels.
