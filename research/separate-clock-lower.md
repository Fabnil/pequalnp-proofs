# Perfect accuracy at one input forces every sample to be large

Let $h$ be a Boolean function on $n$ bits and let $b$ be the one-pulse target from RankBarrier. The target on separate raw inputs is
\[
f(X,z)=\operatorname{evenParity}(|z|)\oplus b(X).
\]
For $t\ge2$, let $K=2^t-1$, $M=3K$ and use $2M-5$ clock bits. The base word $X$ has $3n+5$ bits. A sample is a circuit of fan-in at most two with at most $t$ NOT gates.

With a polynomial-size ordinary circuit for $h$, three small equally weighted samples attain error exactly $1/3$ at each input. Now impose perfect correctness at the all-zero input and keep error at most $1/3$ elsewhere. Every positive-mass sample of every finite distribution satisfying this profile computes $h$ through a monotone rank test and a wire projection. Its monotone circuit uses at most $s+t$ gates for sample size $s$. The weights and sample sizes can vary arbitrarily. At unrestricted size this profile is feasible exactly when $h$ is monotone. [Cheap baseline and feasibility construction](ClockPulseUpper.lean) · [Per-sample extraction](ClockPulseAllSamples.lean) · [Feasibility equivalence](ClockPulseSeparation.lean)

For bipartite perfect matching, fix $t=2$. The total arity is $N=3n+18$, where $n$ is the number of edge bits. Matching has ordinary polynomial-size circuits. Rao's monotone lower bound, applied to the monotone circuit extracted from each sample, gives $\exp(\Omega(N^{1/4}))$ gates for **each** positive-mass sample when the all-zero answer must be exact. The calibrated profile still has a three-sample realization at unrestricted gate size. The Lean theorem proves the per-sample transfer. The asymptotic application uses the external matching lower bound. [Rao, revision 5](https://eccc.weizmann.ac.il/report/2026/129/)

## Why each live sample crosses a block

For each nonzero clock level $w$ define $A_w=(0,z_w)$ and $B_w=(1,z_w)$, where the first $w$ clock bits are set. Write $q=\lceil w/2\rceil$. The drops below $A_w$ give mean rank at least $(q+1)/3$, using the extra accuracy at zero. The drops above $B_w$ give mean rank at most $(q+2)/3$. A fixed live base pulse between those anchors requires mean rank rise at least $1/3$. Thus all three inequalities are equalities. For each sample of positive weight the rank increases by one at the block's drop or stays constant across the entire block. A rank rise selects an exact monotone projection of $h$. [Anchor and probe statements](ClockPulseRank.lean)

The pulse rank is the right-anchor rank on an even level and the left-anchor rank on an odd level. The intervening even pulse and monotonicity order the right anchor at any odd $w$ below the left anchor at $w+2$, in rank for each live sample. Their mean ranks coincide, so those ranks agree samplewise. The first edge, from zero to $A_1$, starts at rank zero and uses at most one unit. The last $B_{2M-5}$ has rank $K$ in every live sample. Joining the odd blocks proves that each such sample crosses an odd block. This also gives a deterministic way to locate the rank test by at most $2(M-2)$ evaluations of the sample's NOT transcript. [Joined ranks and existence of a crossing](ClockPulseAllSamples.lean)

## Moving the clocks into the data

At the critical total arity $N=6K-1$ take any $6K-5$ raw coordinates as clock bits. For the same base pulse $b$, the canonical base score $B^*$ has values at most two. The test for a pulse below a given word reduces to two ordinary evaluations of $h$, at the extreme data allowed by the two rail conditions. Thus all ordinary tests for $B^*$ have a polynomial-size implementation whenever $h$ does.

The combined score is $1+|X|_C+B^*(X)$, where $C$ is the set of clock coordinates. It is monotone, has the correct parity and equals one at zero. Because only four coordinates are outside $C$, it differs from $|X|$ by at most three. Each threshold lives in a band of width five and can be compiled to a small monotone circuit. Three-shift rounding then gives a polynomial-size triple with the exact-zero profile for any such overlay. This covers perfect matching as well, by padding the base input with ignored bits to the required shape. [Base score thresholds](BasePulseScoreCircuit.lean) · [Formal overlap compiler](OverlapPulse.lean)

A separate mathematical note gives a compiler for general promises when their ordered-drop count is at most $M-1$ and the arity is $2M-1+d$. Ordinary threshold circuits can be compiled in a band of width $d+1$. Under $\mathrm P=\mathrm{NP}$ this gives uniform polynomial-time synthesis at constant $d$ for efficiently verifiable labels. The direct clock overlay already has small ordinary threshold circuits, so that particular route cannot retain the matching lower bound. [Arity analysis](rank-score-arity-slack.md)
