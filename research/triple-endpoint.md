# Three circuits at the exact one-third profile

Use the checkpoint promise for verifiers $V,W$ on $m\ge3$ data bits. Set $K=2^t-1$, $M=3K$ and $N=6m+p=2M-1$. This choice of padding is possible with $N\le12m+5$. The profile requires error at most $1/3$ on the promise and a correct answer on the all-zero word with probability 1.

* Every finite distribution attaining the profile with at most $t'$ NOT gates per sample satisfies $M\le3(2^{t'}-1)$. This bound applies to arbitrary sample sizes and weights. Thus $t$ is the minimum possible per-sample NOT cap for this padding. [Lean bound](TripleBudgetLower.lean)
* At least three positive-mass samples are necessary. A sample with mass above $1/3$ would have to agree on the entire promise, which would exceed its NOT budget on the unconditional drop chain. Hence three positive-mass samples also force weights exactly $1/3$. [Lean support bound](TripleBudgetLower.lean)
* Three equally weighted samples suffice. A size-$k$ ordinary separator for the conflict-free data and circuits for the two verifiers give a polynomial bound on the size of each output circuit. The gate budget is explicit. [Lean compiler](TripleEndpoint.lean)
* Given any such triple in the gate-list model, all three circuits use exactly $t$ NOT gates. At two fixed input words there is exactly one position in the list whose actual NOT transcript rank increases. Compare that circuit's rank at a pivot to its rank at the first word. The resulting Boolean function separates every conflict-free data word. For sample size $s$ the ordinary separator has size at most $m+2+2(s+t)+3$. [Lean extraction](TripleEndpoint.lean)

A $t$-NOT circuit has a monotone rank in $\{0,\ldots,K\}$ from the bits read by the NOT gates in evaluation order. At a drop from 1 to 0 the rank increases. On the unconditional track of $M-1$ ordered drops, the error caps give intact mass at least $2K/M$ on the first pair and at least $K/M$ on every other pair. Their sum is $K$, which uses the entire rank budget. Equality forces each live sample to spend a unit on each of its $K$ intact pairs and none in the gaps. Transport across the two adjacent layers of each fixed subcube gives a samplewise rank bracket for every pivot. The left and right witness paths force equality with the upper and lower reference mean ranks respectively. Equality of means with a pointwise bracket gives the matching rank for each live sample. At general saturated gain $K/M$ the extraction applies to all finite distributions, with acceptance probability $K/M$. [General capacity theorem](CentralEndpointSample.lean)

For the converse, first use the separator to mask the two verifiers. The critical cut yields a monotone integer score $S$ with the desired parity on the promise, small monotone tests for its thresholds, $S\le6K-1$, and odd base $S(0)$. At level $w=S(X)$ write
\[
 a=\left\lfloor w/2\right\rfloor+\mathbf1[S(0)<w],\qquad
 b=a+1+(w\bmod 2)+\mathbf1[w=S(0)].
\]
Both are nondecreasing in $w$, $1\le b-a\le3$, and $a\le3K$. For $j=0,1,2$, define
\[
 H_j(w)=\left\lfloor(a+j)/3\right\rfloor+\left\lfloor(b+j)/3\right\rfloor.
\]
Its parity bit is 1 on exactly $b-a$ shifts. The bound $H_j\le2K+1$ gives a $t$-NOT implementation using its monotone thresholds. These thresholds are comparisons of the original score at level indices, which can be found by a finite numerical scan. All three parities agree with the target when $w=S(0)$, and two agree at every other level. [Score construction](TripleCheckpointScore.lean) · [Three-shift rounding](TripleRankRound.lean)

## Consequences for 3-SAT

Lean proves that $\mathrm{NP}\subseteq\mathrm{P/poly}$ is equivalent to polynomial-size triples with this profile on the fixed prefix-query family of a 3-SAT verifier. The reverse direction uses one exact separator at each prefix followed by verification of the full assignment. The construction handles both extendible choices and both impossible choices without imposing a label on either case. A superpolynomial size lower bound for this family would imply $\mathrm P\ne\mathrm{NP}$. [Formal equivalence](TriplePrefixEquivalence.lean)

There is also a uniform consequence. A deterministic polynomial-time generator of the three raw circuits for each query length and prefix position implies $\mathrm P=\mathrm{NP}$ by evaluating six reference inputs and reading the unique selected rank threshold. Under $\mathrm P=\mathrm{NP}$, decide left-witness existence in polynomial time and compile the resulting separator by the explicit masked-cut and rounding constructions. That gives the converse for this generator model. The uniform algorithmic statement uses the finite Lean theorem and the standard uniform unrolling of polynomial-time computations into circuits.

The count of preserved drops is a probabilistic inversion-complexity argument. Here the exact error at the first point and the geometry of the middle layers also recover an individual exact circuit for a different function. [Morizumi, *Limiting Negations in Probabilistic Circuits*](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1799-13.pdf)

## Related bounds

The same $1/3$ profile gives an unconditional exponential gate lower bound when the clock and the monotone matching input use separate coordinates. The arity then exceeds $6K-1$. Three small circuits already give error $1/3$ everywhere before the zero-error requirement is imposed. Imposing that requirement makes all three circuits large. This example lies outside the arity used in the 3-SAT equivalence. The companion note also quantifies why a monotone CLIQUE–COLORING reduction through a very narrow weight band cannot give the missing lower bound under an efficient decoding assumption. [Separate-clock lower bound and narrow-band obstruction](calibrated-phase-lower.md)

For one NOT, the fixed two-probe test can lose a constant fraction of its correct candidates under a pointwise excess of order $M^{-3}$, even on an easy verifier pair and polynomial support. A direct average of the transcript ranks allows excess of order $M^{-2}$ with a sufficiently small constant. [Stability bounds and examples](two-probe-stability.md)
