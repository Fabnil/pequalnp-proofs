# Two ordered transitions suffice on five states

For every \(H\in\mathsf P^{\Sigma_2^{\mathsf P}}=\Delta_3^{\mathsf P}\), one can construct a succinct graph per input length with five ordered states, two nonidentity nondecreasing transitions and idle steps. Its start is 0 and its forbidden finish is 4. At a fixed address for each input \(x\), every coherent cut gives \(H(x)\).

## The five-state word

Read words in chronological order. Use \(a=00124\), \(b=13344\) on \(0<1<2<3<4\). Both fix 4. A row has a Boolean label and \(j\) counterexample marks. It qualifies exactly when \(j=0\). The row and finish words are
\[
 F_j=(ba)^j\,ab\,(aba)^j(baa)^j,\quad
 D_j=(ba)^j\,a,\quad
 J_j=b\,(aba)^j\,baa\,(ba)^j\,a,\quad
 Z=bbaaa.
\]
The tables of \(ba,aba,baa\) are \(02244,00224,01144\), respectively, and all three are idempotent. On the ordered pair \((0,1)\), \(F_0\) gives \((1,1)\), \(D_0\) gives \((0,0)\), and \(J_0=Z\) gives \((0,4)\). For \(j>0\) all three row words return \((0,1)\). For example \(F_j\) for \(j>0\) visits \((0,2),(1,3),(0,2),(0,1)\) at the four factor boundaries. [Finite transition and cut proofs](OrderedFiveStates.lean)

In increasing candidate order use \(F_j\) for a true label and \(D_j\) for a false label. At the midpoint the trajectory from zero equals the last qualifying label, with default zero. In reverse order use \(D_j\) for a true label and \(J_j\) for a false label. All these reverse words fix 0 and 4. The queried state 1 reaches 0 for true and 4 for false at the first qualifying row in this order. With no qualifying row it stays 1 until \(Z\), then reaches 4.

Each block returns 0 to 0 and fixes 4, so arbitrary blocks concatenate safely. At a true probe the start reaches 1. At a false probe the path from 1 reaches 4 and every subsequent transition fixes 4. These two paths force the probe label in every cut.

## Addressing and hardness

Let \(x,u,z\) have \(n,p,q\) bits. The predicate \(R(x,u,z)\) says that \(z\) is a counterexample to row \(u\). For each factor \(w^j\), scan all \(2^q\) columns and emit \(w\) at a mark and identities otherwise. At most six phases per row and four slots per column suffice. Use \(2^{q+5}\) steps per row and four equal regions per input block. The scans occupy 00 and 01. The finish begins at 10, with later steps idle. Complement the row bits in the reverse scan. The horizon is \(2^{n+p+q+7}\), and the state-1 probe layer is
\[
\operatorname{val}(x)\,2^{p+q+7}+2^{p+q+5}.
\]
The layer takes \(n+p+q+8\) bits including the terminal address, and the state takes three. Varying \(x\) changes only its field. The evaluator has size polynomial in the address widths and the sizes of \(R\) and the row-label circuit. It uses at most one counterexample test per layer.

For an adaptive \(\Sigma_2\) computation, put guessed oracle answers first in the row bits and existential witnesses afterwards. Simulate the machine with the guessed answers. Each guessed yes requires its witness to pass every universal test for that query. A no guess has no witness obligation. A counterexample index names a guessed yes query and a failed universal test. A correct yes permits an extension by guessing no everywhere later. An incorrect yes has no qualifying extension. Hence the lexicographically last qualifying row gives the actual transcript. Label it by the machine's output. This gives a fixed-address readout for any \(H\in\Delta_3^{\mathsf P}\), including a complete language.

## Minimal width in the one-graph oracle model

The deterministic four-state obstruction with two transitions rules out a universal one-graph decoder for independent tables. The five-state construction works on those same tables and reads one raw mark per layer. Thus five is the minimum width in the shared-graph raw-table model with that preprocessing and arbitrary coherent cuts. The lower bound uses independent raw bits. The upper bound also applies to ordinary circuit descriptions of the verifier. [Four-state obstruction](ordered-adaptive-barrier.md) · [Four-state three-transition construction](ordered-rank-replays.md)

The multiple guarded powers in \(F_j\) and \(J_j\) act on different pairs of intermediate states. For this alphabet the idle steps are essential in the oracle model. Each two-letter word without idles has rank at most three. It contains the rank-three letter \(b\), or equals \(a^2=00014\). Group any suffix into two-step maps, padding the end with at most one \(a\). Padding preserves whether a trajectory ends at 4. The grouped suffix has rank at least two on a safe word, since the trajectory from 0 stays below 4 and the trajectory from 4 stays there. The rank-envelope algorithm at \(k=3,r=2\) evaluates the canonical backward cut in \(\mathsf P^{\mathsf{NP}}\) relative to local raw tests. A decoder using that cut and relative NP preprocessing would give a relative \(\mathsf P^{\mathsf{NP}}\) algorithm for the some-empty-row predicate on independent tables. The sparse-table adversary rules this out. [Rank-envelope evaluation](ordered-dense-rank.md) · [Sparse-table adversary](ordered-two-generator-barrier.md#idles-can-matter-even-with-two-generators)

The same obstruction holds if every idle run has length at most \(G=\operatorname{poly}\) in the address widths. Group \(2(G+1)\) physical slots at a time. Each complete group has at least two nonidentity steps, so its product has rank at most three and can be evaluated using polynomially many raw reads. Pad the final group as above. This conclusion is specific to \(a=00124,b=13344\).
