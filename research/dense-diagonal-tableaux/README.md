# A compression criterion on accepting tableaux for a fixed diagonal

Let $E=\mathsf{DTIME}(2^{O(n)})$. There is one fixed machine $D$ in $E$ with the following property. Fix any sound and complete polynomial-time local-table interface for $L(D)$. If $\mathsf P=\mathsf{NP}$, there are constants $i,j,n_0$, with $j\ge 1$, such that for every $n\ge n_0$ and every $x\in 1^i0\{0,1\}^{n-i-1}$, the machine accepts $x$ and every valid accepting-table circuit for $x$ has more than $2^{\lfloor n/j\rfloor}$ gates. This forces hard accepting tables on a fraction $2^{-(i+1)}$ of all words at every sufficiently large length.

A sufficient route to separation is to prove that for each prefix $1^i0$ whose entire cylinder is eventually accepted, there are infinitely many lengths with at least one input in that cylinder having a valid circuit of size $2^{o(n)}$. The inputs and the lengths may depend on $i$. In particular, a subexponential upper bound along an infinite subsequence of each eventually accepting ray $1^i0^{n-i}$ would suffice. The quantitative theorem also rules out, under $\mathsf P=\mathsf{NP}$, subexponential circuits for all but $o(2^n)$ accepting inputs on infinitely many common lengths.

## Model

On an input $x$ of length $n$, a challenge is a word $u$ of length $p(n)$ for a fixed polynomial $p$. A deterministic polynomial-time function computes a list of query addresses of length $p(n)$ from $(x,u)$. A deterministic polynomial-time predicate then checks the answers. For each yes input, there is one address function that passes every challenge. Soundness asserts that any function passing every challenge for $x$ implies $x\in L(D)$. A circuit for the table has $p(n)$ input bits and one output bit. Its fan-in is at most two, and it can depend on $x$. The same circuit answers all addresses and all challenges for that input. The project has verified an interface of this form for every language in EXP. [Verified EXP local-table interface](https://opengoat.com/c/pnp/t/3c0953b405c083fbba34db8a7a2b0d9c0676007ae4c27ec0c2004d74894f13fb.json)

## Proof

Enumerate deterministic machines $M_i$ by their finite binary descriptions, with invalid descriptions assigned the rejecting machine. Given $x=1^i0w$ of length $n$, $D$ simulates $M_i(x)$ for at most $2^n$ simulated steps. It accepts exactly when that simulation fails to accept within the allotted steps. On all-ones inputs it rejects. Computing the description and counting the simulated steps, with the polynomial overhead of one fixed universal simulator, keeps $D$ in $E$. For each fixed polynomial-time decider, its index has a full prefix cylinder on every sufficiently large length, and its bounded simulation finishes there. Hence $L(D)\notin\mathsf P$.

For the fixed local-table interface, let $H(x,1^s)$ assert that a syntactically valid circuit with at most $s$ gates passes all challenges for $x$. An existential string specifies the circuit. A universal string specifies the address challenge. Checking the syntax, computing the query list and evaluating the circuit on it all take polynomial time in $|x|+s$. Fan-in two bounds the truncated circuit description by $O((s+p(n)+1)\log(s+p(n)+2))$ bits. Thus $H$ belongs to $\Sigma_2^P$ in the combined input length. Soundness gives $H(x,1^s)\Rightarrow x\in L(D)$ for every budget.

Assume $\mathsf P=\mathsf{NP}$. For a fixed proposed code, the existence of a failing challenge is in NP and therefore in P. With this subroutine, $H$ is itself in NP by guessing the code, so fix a deterministic polynomial-time algorithm for $H$. Choose a fixed integer $j$ large enough that a machine $B$ which writes the budget $s(n)=2^{\lfloor n/j\rfloor}$ in unary and then calls that decider always finishes within $2^n$ steps at sufficiently large lengths. If the decider takes $O(N^K)$ steps on a budget packet of length $N=O(n+s)$, any $j>2K+2$ suffices after absorbing polynomial preprocessing in $n$. In particular the runtime claim uses a unary budget, so the existential circuit description can have length polynomial in the encoded input to $H$.

Let $i$ be the index of this fixed machine $B$. On its entire cylinder at all sufficiently large lengths, the diagonal gives $D(x)=\neg B(x)$. Soundness of $H$ gives $B(x)\Rightarrow D(x)$. Together these force $D(x)=1$ and $B(x)=0$ for every input in the cylinder. The latter equality rules out every valid circuit within the budget. For the compression corollaries, a $2^{o(n)}$ upper bound on any of the indicated infinite subsequences is eventually less than the fixed bound $2^{\lfloor n/j\rfloor}$.

The classical Meyer consequence starts from polynomial circuits for all of EXP and uses a local tableau, a guessed circuit and universal challenge verification. Here the gate bound is encoded in unary and the diagonal acts on a full prefix cylinder of its tester. These changes give a size threshold and a common-length criterion for a single machine. [Karp and Lipton, Theorem 6.6 and Corollary 6.7](https://www.e-periodica.ch/cntmng?pid=ens-001%3A1982%3A28%3A%3A77#page=6) · [Impagliazzo, Kabanets and Wigderson, *In Search of an Easy Witness*](https://www.cs.sfu.ca/~kabanets/papers/exp_journal.pdf)

## Tests of the compression premise

A short description of the input or program does not bound the circuit complexity of answering queries about its run. For example, with a canonical machine-table interface that exposes a stable output tape, a fixed rejecting program on a padded length-$n$ input can write the truth table of any fixed $f\in E$ on $\lfloor n/c\rfloor$ variables for sufficiently large constant $c$. The program has time to enumerate all those inputs and evaluate $f$ within the diagonal cutoff. The diagonal accepts that entire prefix. A circuit for the canonical table, queried at the output positions of a fixed completed row, yields a circuit for $f$ by hardwiring the time and exposing the varying address bits. Thus unary padding alone leaves a circuit-compression problem for the run. This projection applies to a trace format with the indicated output positions. The diagonal theorem above uses the soundness of the table verifier and applies to any interface in the model.

There are explicit easy cylinders. If a fixed simulated program runs in polynomial time and the canonical trace freezes on halting, only polynomially many cells and time steps belong to the active computation. A circuit can hardwire that array and the final row, select by the time and cell fields, and return a blank outside the occupied cells. This supplies polynomial-size tables for the accepting inputs in such cylinders despite the exponential horizon.

Sampling a few raw local constraints does not replace the universal test. Take a rejecting all-zero initial configuration and the transition that copies each cell. For each possible time $t>0$, a forged table can switch a single cell from zero to one exactly at $t$ and retain it thereafter. Its initial row, accepting output and all other local transition constraints agree with the tests. For some $t$ an oblivious distribution of challenges misses the unique defect with probability at least $1-1/T$, where $T$ is the number of candidate switching times. A randomized version needs a verifier with a stronger soundness property.

## Canonical tables and alternative witnesses

[Rays.md](Rays.md) gives a single fixed accepting ray whose canonical tables admit arbitrarily small exponential circuit rates on unbounded lengths exactly when every language in $E$ has that property. Aligned blocks in the frozen row let one recover the entire truth table of each language on a linearly rescaled length by fixing a suffix of the address.

[WitnessRegions.md](WitnessRegions.md) characterizes the regions with polynomial-size valid tables when the local interface may vary. These are precisely the $\Sigma_2^{\mathsf P}$ subsets of the target language. Re-encoding gives a zero table on any specified finite collection of accepting ray tails, including the printer's ray. For all eventually accepted rays, the remaining condition at one common polynomial budget is a single $\Sigma_2^{\mathsf P}$ subset meeting each such ray infinitely often.

[ExponentialRegions.md](ExponentialRegions.md) treats exponential budgets with linear address width and a deterministic $E$ bit evaluator. For languages with sufficiently frequent accepted lengths, realizing even an empty region is equivalent to almost-everywhere exponential circuit hardness in $E$. Under that assumption, all $NE$ sublanguages can be realized by local certification of the fallback's guard bits.

## Lean verification

[`Cylinder.lean`](Cylinder.lean) checks the logical implication on a whole prefix cylinder and the exact lower bound $2^{n-i-1}$ on the number of hard accepting words. [`BudgetLgp.lean`](BudgetLgp.lean) constructs the unary-budget language in level two of the polynomial hierarchy using the repository's circuit encoding, gate count and evaluator. Its local query compiler premise is the type of a recorded Desk result. It also takes the address-query and test complexity hypotheses of the chosen interface. The construction of $D$ and the simulation-time estimate are proved in the text above. [Recorded local query compiler](https://opengoat.com/c/pnp/t/88efd68206180d592c8d028949cdd939a63b19798599f12c47128e1ca4469522.json)

[`SuffixRates.lean`](SuffixRates.lean) checks the exact integer-rate restriction and common-length transfer. [`GuardedWitnessRegions.lean`](GuardedWitnessRegions.lean) checks the alternative interface's two cases, the one-hot witness-bit encoding and the actual fan-in-two bound for the parity bank. The tape-machine implementations, the polynomial-time packet and test implementation for the new interface, and the tally padding argument are proved in the text.

[`CertifiedGuardRegions.lean`](CertifiedGuardRegions.lean) checks the two modes at exponential budgets, a tagged circuit for any cheap witness, and the fallback constructor with a certified guard. [`DenseHardSuffixes.lean`](DenseHardSuffixes.lean) checks the exact transfer of lower bounds from restrictions of differing widths at each sufficiently large length.

Run these commands from the repository root with the project's Lean toolchain and Mathlib cache.

```sh
src="$PWD/research/dense-diagonal-tableaux"
build="$(mktemp -d "$src/.lean-build.XXXXXX")"
cd lean
lake build PEqualNP.MetaComplexity.Helpers.LgpB.LgpInP \
  PEqualNP.Library.SearchHelpers.TableauStepWLoop PEqualNP.Library.L055 \
  PEqualNP.Library.Machines.LenLE PEqualNP.MetaComplexity.Helpers.Machines.StrEq \
  PEqualNP.MetaComplexity.Helpers.Hardwire PEqualNP.MetaComplexity.Helpers.PermInputs \
  PEqualNP.MetaComplexity.L011
lake env bash -c '
  set -eu
  export LEAN_PATH="$2${LEAN_PATH:+:$LEAN_PATH}"
  for module in AddressCodec BudgetPredicate BudgetLevel BudgetLgp Cylinder \
      SuffixRates GuardedWitnessRegions CertifiedGuardRegions DenseHardSuffixes; do
    lean --root="$1" -o "$2/$module.olean" "$1/$module.lean"
  done
' check "$src" "$build"
```
