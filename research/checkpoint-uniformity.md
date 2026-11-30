# Uniform synthesis at the critical NOT budget

Circuits are explicit topologically ordered fan-in-two gate lists over AND,
OR and NOT, with constants and explicit input arity. The encoding length
counts the arity. For a verifier pair with \(m>0\) data bits and \(m\)
witness bits per verifier, choose \(r=\lfloor\log_2(6m)\rfloor\) and
\(N=6m+p=2^{r+1}-1<12m\). This is one NOT below Fischer's general budget.

Consider two synthesis problems.

1. Given explicit verifiers \(V,W\), output an explicit circuit with at most
   \(r\) NOT gates satisfying [the checkpoint promise](PromiseCriticalPair.lean).
2. Given an explicit ordinary circuit on \(N=2^{r+1}-1\) inputs, output an
   equivalent circuit with at most \(r\) NOT gates whenever one exists.
   On the remaining inputs the algorithm may return any answer.

**Either problem has a deterministic polynomial-time synthesizer if and
only if \(P=NP\).** One call suffices for the first problem in the reduction
from CircuitSAT. The second reduction uses at most one call per witness bit.
These are uniform reductions on gate lists. The finite extraction and
compilation facts used below are proved in Lean.

## Read the next assignment bit

For a returned circuit \(C\), evaluate the pivot word of the current data
\(z\). Read the bits entering the NOT gates in topological order as a
big-endian integer \(R_C\). The extracted bit is
\(\mathbf 1\{R_C\ge \lfloor(3m+1)/2\rfloor\}\). Thus it is computable
in polynomial time from the actual gate list. The Lean proof gives this
specific evaluator and forces its result on each data word with exactly
one accepting witness type. [Extraction](CheckpointOracleSearch.lean)

For the first problem hardwire the given CircuitSAT instance \(\varphi\).
Use a data word consisting of a padded assignment prefix and a one-hot
index of the next bit. The two verifiers check that a witness satisfies
\(\varphi\), agrees with the prefix before that index, and uses the designated
next bit. The index test and prefix comparisons are a polynomial-size
gate block. The original witness circuit can be shared across indices.
Any extra witness ports are ignored. Run synthesis once, then evaluate
the extracted bit for each successive prefix. A viable prefix stays
viable even when both next bits are allowed. Finally check the assignment
in \(\varphi\). Zero-variable instances can be evaluated directly.
[Index and selector](IndexedPrefixCheckpoint.lean)

For the second problem hardwire the current prefix before each synthesis
call. Both verifiers now ignore their data word. Their languages are
disjoint whenever at most one branch can continue, so their ordinary
two-checkpoint function has a critical implementation. Supply its
explicit ordinary gate list to the synthesizer. When both branches
can continue, any bit preserves viability. In that case a timeout,
malformed list or absent answer can be mapped to the default bit.
Use a polynomial time cutoff that bounds the given solver on feasible
instances. After processing every bit, verify the assignment.
[Search under the total-function promise](CheckpointOracleSearch.lean)

## Construct the gates given \(P=NP\)

For the first problem, under \(P=NP\) fix a deterministic polynomial-time
algorithm for the language of pairs \((V,z)\) with an accepting witness.
Unroll its polynomially bounded computation and hardwire \(V\), leaving
\(z\) as inputs. This produces an explicit polynomial-size circuit for
\(d(z)=[\exists u\,V(z,u)]\) in polynomial construction time.

Use \(V'=V\land d\) and \(W'=W\land\neg d\) and form their ordinary
pair-parity circuit \(f\). On every required word it agrees with the
original verifiers. The cut \(c\) is true below weight \(2m\), follows
\(d(\operatorname{data}(X))\) between weights \(2m\) and \(4m\), and is
false from weight \(4m\) on. Its closure follows from the one-hot data
encoding, which forces comparable interior words to have the same data.
[Masked completion](CheckpointWidthOne.lean)

For completeness, the circuit generator used here operates directly on
gate lists once ordinary circuits for \(f,c\) are known. Let \(w\) be
Hamming weight and let the score \(S\) equal \(w\) where \(f\) disagrees
with parity starting at one. At the other vertices use \(w+1\) if \(c\)
is true and \(\max(w-1,0)\) otherwise. The cut gives monotonicity of \(S\)
and \(S\bmod 2=f\). Write \(A_t=[S\ge t]\) for \(1\le t\le N\).
Each such threshold is zero below weight \(t-1\) and one above weight
\(t\). With \(H_j=[w\ge j]\) and \(b_t=f\) for odd \(t\), \(b_t=\neg f\)
for even \(t\), an ordinary circuit for it is
\[
A_t=H_{t+1}\lor(H_t\land(b_t\lor c))\lor(H_{t-1}\land b_t\land c).
\]
Weight threshold gates can be written using the prefix counting recurrence
\(H_{i,j}=H_{i-1,j}\lor(x_i\land H_{i-1,j-1})\) with its constant boundary
values. [Score circuit](CriticalScoreCompiler.lean)

To write a monotone threshold circuit on the two variable layers \(q,q+1\),
pin each input \(i\) to zero and compile its restriction on the single
layer \(q\). On this layer the complement of bit \(j\) is the monotone
test that at least \(q\) of the other bits are set. Duplicate ordinary
internal wires with both polarities, using De Morgan's laws for AND and OR
and swapping the two wires at NOT gates. Add weight guards to give the
single-layer simulation output zero below \(q\) and one above \(q\).
Use these monotone restrictions as the negative input wires of one
two-polarity copy of the original threshold. At an accepted word the
new negative wires dominate the actual complements. At a rejected word
they are dominated by the actual complements. The monotone copy is
therefore correct. The procedure only relabels wires and clones fixed
gate blocks. [Kardeş, Lemma 5.1](https://eccc.weizmann.ac.il/report/2026/354/download/#page=10)

Set \(M=2^r\). To complement the sorted even thresholds
\(Y_j=A_{2j}\) for \(1\le j<M\), use \(Z=\neg Y_{M/2}\) and recurse on
the sorted list \(U_i=(Y_i\land Z)\lor Y_{M/2+i}\) for \(1\le i<M/2\).
The corresponding complements are \(Z\land\neg U_i\) and
\(Z\lor\neg U_i\). The empty list costs zero gates. This uses one
NOT per recursion level. The output is the OR of
\(A_{2i+1}\land\neg A_{2i+2}\) for \(0\le i<M\), with \(A_{2M}=0\).
For ordinary sizes \(g,h\) of \(f,c\) this writes
\(O(N^5+N^2(g+h))\) gates in polynomial time with at most \(r\) NOT gates.
[Lean budget](CriticalScoreCompiler.lean) · [Fischer, 1975](https://doi.org/10.1007/3-540-07407-4_9)

For the second synthesis problem a separate uniform algorithm follows
from the existing finite bound for feasible total circuits under
polynomial-size 3-SAT circuits. Under \(P=NP\) this gives a fixed
polynomial bound in the input arity and the input gate count.
For a candidate gate-code prefix, ask if it extends to an admissible
bounded encoding of a circuit with at most \(r\) NOT gates, equal to the
input circuit on every Boolean word. This has an existential circuit
quantifier followed by a universal input quantifier and a polynomial-time
predicate. Use a fixed polynomial code length with padding. Since the
polynomial hierarchy collapses to \(P\) under \(P=NP\), extend the code one
bit at a time. [Finite size bound](DropRankNearFischer.lean)

## Validation and verifier-query access

Validation of a supplied circuit at the critical budget is
\(\Pi_2^P\)-complete. Given legal gate lists, the comparison can be
written as \(\forall X\,\exists u,v\). For each \(X\), require agreement
or require checkpoint weight and acceptance by both verifiers at the
decoded data using \(u,v\). Evaluation and the syntactic budget checks
take polynomial time.

For hardness, take a quantified Boolean instance
\(\forall z\,\exists w\,W(z,w)\). Pad the two words to equal positive
width, ignoring unused ports. Use \(V\equiv 1\). The fixed candidate
computes the pair-parity function for two entirely rejecting verifiers.
Its cut uses \(d\equiv 0\), so the explicit width-one generator above
writes its critical gate list without \(W\). If every data word has
a \(W\)-witness, both checkpoints are free at every data word. If some
data word lacks one, its canonical lower checkpoint distinguishes
the candidate from the required value. This gives a polynomial many-one
reduction. The instance also has an always-valid polynomial-size
completion using the opposite constant choice.
[Lean equivalence](CheckpointValidation.lean) · [Stockmeyer, 1976](https://research.ibm.com/publications/the-polynomial-time-hierarchy)

With membership queries instead of explicit gate lists, a deterministic
correct synthesizer must read all \(2\cdot2^{2m}\) verifier cells on
the entirely rejecting pair. An unread accept bit can be flipped to
one. The resulting pair remains disjoint, its query transcript is
unchanged, and the required value at its canonical checkpoint changes.
Reading both tables suffices when computation and output size are
unrestricted. This gives the exact deterministic query count in that
model. [Finite adversary proof](CheckpointQueryLower.lean)
