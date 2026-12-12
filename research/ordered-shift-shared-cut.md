# One shift graph per input length and small cuts

Consider safe succinct graphs whose transitions are the two saturated shifts on \([0,N]\cap\mathbb Z\), with binary \(N\) and horizon \(T\). The word is given by a Boolean circuit for the letter at a binary index. There is a nonempty set of starts and only the top state \(N\) is forbidden at the final layer.

1. A backward coherent cut can be evaluated in \(\mathsf{PP}\) with two integers of graph-specific advice, each of \(O(\log(T+1)+\log(N+1))\) bits.
2. Every \(\mathsf{PP}\) language admits a uniform family of such graphs, one per input length, in which one fixed state at a layer addressed by the input has the same forced label in every coherent cut. The start set is a binary-addressed interval.

Consequently a single polynomial bound on Boolean circuit size for coherent cuts over this class exists exactly when \(\mathsf{PP}\subseteq\mathsf{P/poly}\).

## A suffix threshold with two pieces of advice

Let \(P_t\) be the signed prefix sum through layer \(t\), with \(P_0=0\). For a suffix starting at \(t\), use the relative shift \(S_i=P_i-P_t\) for \(t\le i\le T\). After subtracting the running shift, the successive moves clip the relative position to \([-S_i,N-S_i]\). If these intervals have at least two common integer points, the resulting map is clipping to their intersection followed by translation by \(P_T-P_t\). If the suffix has rank one, safety with a nonempty start set forces its unique final value to differ from \(N\). [Suffix analysis](ordered-unit-defect-trajectories.md)

At rank at least two the preimage of \(N\) is empty unless \(P_T\) is the maximum prefix sum on the suffix. When that maximum equals \(P_T\), the preimage is exactly \([N-P_T+P_t,N]\cap\mathbb Z\). Indeed the upper endpoint of the clipped relative interval is \(N-P_T+P_t\), and only inputs at or above it clip to it. The property that the preimage is nonempty persists as \(t\) increases, because a point reaching \(N\) at the end has a successor still reaching \(N\). Let \(\tau\) be the first such layer. It exists at \(T\). The backward cut at layer and state \((t,a)\) is precisely
\[
 [t<\tau]\ \lor\ [a<N-P_T+P_t].
\]
Given the word description and \(\tau,P_T\), the remaining computation is a binary comparison and a single \(\mathsf{PP}\) count comparison for \(P_t\). If \(\mathsf{PP}\subseteq\mathsf{P/poly}\), apply the circuit bound to the language of descriptions, parameters, advice and addresses, then fix the description and advice inputs. This gives a polynomial-size cut circuit for each safe graph. The proof is an existence argument for the circuits.

## A shared graph for arbitrary majority predicates

Fix \(L\in\mathsf{PP}\). For each input length \(n\), let \(V(x,z)\) be its polynomial-time verifier, using \(q(n)\ge1\) binary choices \(z\), with a strict majority required for membership. Put \(M=2^{q(n)}\) and \(N=4M+2\). The start set is the interval \([0,2M+1]\), represented by a comparator on the binary state address.

Begin with \(DU\), which fixes every state in \([1,2M+1]\). Concatenate a \(4M\)-letter block for each \(n\)-bit \(x\) in lexicographic order. In the first half, each \(z\) contributes \(UU\) if \(V(x,z)\) holds and \(DU\) otherwise. In the second half, reverse the first \(2M\) letters and swap the signs. Each block begins and ends with signed prefix sum zero. Its internal prefix sums lie in \([-1,2M]\). At the middle layer \(t(x)\), the signed sum is \(2s(x)\) where \(s(x)=|\{z:V(x,z)\}|\). After the last block append \(2M\) up steps. Hence \(P_T=2M\) and the overall prefix extrema are exactly \(-1,2M\). The full product has rank \(N+1-(2M+1)=2M+2\) by the interval intersection formula.

The highest start \(2M+1\) stays at \(2M+1+P_t\) throughout. It finishes at \(4M+1=N-1\), so by monotonicity every start finishes below \(N\). Probe the fixed state \(C=3M+2=N-M\) at layer \(t(x)\). If \(s(x)>M/2\), the integer start \(C-P_{t(x)}\) belongs to \([1,2M+1]\). The trajectory from any state in this interval is just its initial value plus \(P_t\), since \(-1\le P_t\le2M\). This start reaches the probe and every cut labels it one. If \(s(x)\le M/2\), the first bad state at that layer is \(N-P_T+P_{t(x)}=2M+2+2s(x)\le C\). Every suffix still has rank at least two and ends at its highest signed prefix sum. The probe reaches \(N\), so every cut labels it zero. This includes exact ties at half.

The word circuit evaluates \(V\) on the row and choice fields, reverses the index in the second half and handles the initial and final shifts by comparison. The horizon is \(2+4M\cdot 2^n+2M\) and the state count is \(4M+3\). The layer \(t(x)=4M\operatorname{ord}(x)+2M+2\) is a concatenation of the input and known low bits. The state address is fixed by \(n\). The description, clock and state address lengths are polynomial in \(n\). Small cuts on these graphs imply a polynomial-size ordinary Boolean circuit for each length of \(L\). The start interval has a fixed comparator. The proof's choice of which start reaches the probe does not occur in the graph description.

## Uniform versus nonuniform

A polynomial-time algorithm that outputs a cut circuit on these safe graphs would decide the \(\mathsf{NP}^{\mathsf{PP}}\)-hard forced-label problem on supplied graphs. That hardness even uses one start. Conversely, if \(\mathsf P=\mathsf{NP}^{\mathsf{PP}}\), the uniform backward-cut predicate runs in polynomial time. Unrolling that predicate with a fixed graph description gives the compiler. This yields an exact deterministic synthesis condition, equivalent to \(\mathsf P=\mathsf{PP}\). Lean checks the clipping intersection identity, the upper endpoint test, and both directions of the shared forced probe under its signed-prefix bounds. The address construction and complexity equivalences are written proofs. [Lean](OrderedShiftEnvelope.lean) · [Axiom audit](OrderedShiftEnvelope.audit.log) · [Per-formula lower bound and uniform upper bound](ordered-unit-defect-trajectories.md)
