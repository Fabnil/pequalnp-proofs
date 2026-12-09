# One start and product rank two suffice for the small-cut equivalence

Consider a chain \(\{0,\ldots,N\}\), with binary \(N\), and a word over the saturated up and down shifts \(U,D\) given by a Boolean circuit on the binary transition address. A cut selects the initial state, is forward closed and excludes the final top state \(N\).

There is a single polynomial bound on the size of ordinary Boolean cut circuits for all safe instances of this form with **one start and full product rank two** if and only if \(\mathsf{PP}\subseteq\mathsf{P/poly}\). The lower bound uses one uniform graph per input length, a fixed probe state and a polynomial-time input-to-layer map. It works even when the start trajectory never clips. The [previous interval-start theorem](ordered-shift-shared-cut.md) used an interval of starts for a direct majority readout.

## A rank-two product with a fixed initial state

Let \(P_t\) be the signed sum of the first \(t\) letters, with \(U\) counted \(+1\) and \(D\) counted \(-1\). Suppose the full range of prefix sums is \([\ell,H]\) in the sense that its minimum is \(\ell\) and its maximum is \(H=P_T\). Choose \(N=H-\ell+1\) and the single start \(s=-\ell\).

In coordinates \(y=a-P_t\), a transition clips \(y\) to \([-P_{t+1},N-P_{t+1}]\). All these intervals, including the initial interval \([0,N]\), have common intersection \([s,s+1]\). The composition of clips to intersecting intervals is clipping to their intersection. The full product therefore has the two outputs \(N-1,N\). The start follows \(s+P_t\) at every layer and ends at \(N-1\).

For the suffix from layer \(t\), its shifted upper endpoint is \(N-H=s+1\) and its shifted lower endpoint is at most \(s\). Every state \(a\ge s+1+P_t\) at layer \(t\) ends at \(N\), so every cut excludes it. The actual trajectory state \(s+P_t\) must be selected. This is the maximum selected state of every cut, including cuts with nonmonotone labels. At a layer with \(P_t\le0\), the fixed state \(s\) is forced to one if \(P_t=0\), and forced to zero if \(P_t<0\). Lean checks the [intersection formula](OrderedShiftEnvelope.lean), [forced boundary and zero probe](OrderedRankTwoSingleStart.lean). [Axiom audit](OrderedRankTwoSingleStart.audit.log)

## An exact count with one probe

Let \(L\in\mathsf{C}_{=}\mathsf P\), the class of zero tests for GapP functions. Write its gap as
\[
g(x)=\sum_{z\in\{0,1\}^q} \delta(x,z),\qquad
\delta(x,z)=1_{V_1(x,z)}-1_{V_2(x,z)}
\]
for polynomial-time witnesses \(V_1,V_2\) and a common number \(q=q(n)\) of guessed bits. Put \(K=2^{2q}\) and \(I=4K\). Start the word with \(D^I U^I\), where the letters are written in chronological order. For each \(n\)-bit input \(x\) in lexicographic order, add a block of \(16K\) letters. Its first half consists of

1. \(D^{2K}\),
2. two letters for each of the \(K\) ordered pairs \((z,w)\), implementing the signed increment \(-2\delta(x,z)\delta(x,w)\) by \(UU\), \(DD\) or \(DU\),
3. \(U^{2K}\), and
4. \((DU)^K\).

The second half reverses the first half and negates all signs. From the start of each block the signed sum remains in \([-I,0]\). The initial down run leaves a buffer of \(2K\), the paired part uses at most \(2K\) more units in either direction, and the up run ends at \(-2g(x)^2\). The last \(DU\) pairs preserve that midpoint value. The reverse half retraces every relative prefix sum and ends at zero. Append one \(U\) after all input blocks. Now \(\ell=-I\) and \(H=P_T=1\) exactly, so take \(N=I+2\) and \(s=I\). The product rank is two and the graph is safe by the preceding calculation.

At \(t(x)=16K(\operatorname{ord}(x)+1)\), the midpoint of the \(x\)-block, the fixed probe \(s\) is forced to one exactly when \(g(x)=0\). Otherwise the gap square makes its signed sum negative and the probe reaches the forbidden top. The word circuit uses comparisons, a reverse address in the second half, and evaluations of \(V_1,V_2\) on fields of the transition address. Its description and both addresses have length polynomial in \(n\). All starts, the probe state and the range promise are independent of the values of the gap. [Fenner, Fortnow and Kurtz on GapP and exact counting](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)

If these graphs have polynomial-size cuts, their forced labels show \(\mathsf{C}_{=}\mathsf P\subseteq\mathsf{P/poly}\). This implies \(\mathsf{PP}\subseteq\mathsf{P/poly}\). First, the zero count criterion for unsatisfiability gives \(\mathsf{coNP}\subseteq\mathsf{C}_{=}\mathsf P\), hence \(\mathsf{NP}\subseteq\mathsf{P/poly}\). Next, the relation \(\#V(x)=k\), where \(k\) is supplied in binary, is in \(\mathsf{C}_{=}\mathsf P\). A nondeterministic machine with its equality circuit as advice can guess \(k\), verify the exact count and test strict majority. It is in \(\mathsf{NP/poly}\). Under \(\mathsf{NP}\subseteq\mathsf{P/poly}\), a circuit for the NP predicate with advice as an explicit input can hardwire the advice at each length. Hence \(\mathsf{NP/poly}\subseteq\mathsf{P/poly}\).

Conversely \(\mathsf{PP}\subseteq\mathsf{P/poly}\) gives small cuts for the entire full-shift class by the [two-parameter backward cut](ordered-shift-shared-cut.md). Under the extra promise that the single start never clips, the cut that selects only \(a=s+P_t\) is also an exact GapP zero test with the word description fixed. Thus the equivalence holds even on this smaller subclass.

## Two probes certify an exact count without a gap square

For any polynomial-time verifier \(V(x,z)\) with \(M=2^q\) choices, let \(c(x)\) count its accepting choices. For each \(x\)-row use the positive zero-net excursion from the [majority construction](ordered-shift-shared-cut.md), then a second copy with signs negated. At the two midpoints \(t^+(x),t^-(x)\) the sums are \(2c(x),-2c(x)\). All sums lie in \([-2M,2M]\). End the whole word with \(D^{2M}U^{4M}\) to attain both endpoints and finish at \(2M\). With \(N=4M+1\) and \(s=2M\), the rank-two calculation applies.

The largest selected state is \(s+2c(x)\) at \(t^+(x)\) and \(s-2c(x)\) at \(t^-(x)\), for every cut. A pair of guesses \(a_+,a_-\) passes the test of being selected at these respective layers and satisfying \(a_++a_-=2s\) precisely if it is this pair of maxima. Indeed each coordinate is bounded from above by its maximum, and the sum attains their combined bound. With a valid cut circuit as advice this gives an unambiguous verification of the exact count, or of any bit or threshold of it by adding the associated check of \(a_+\). The unambiguity is with respect to the valid supplied cut. [Lean uniqueness lemma](OrderedRankTwoSingleStart.lean)

Lean verifies the finite geometry and pair uniqueness. The succinct block descriptions, counting-class reductions and nonuniform equivalence are written proofs.
