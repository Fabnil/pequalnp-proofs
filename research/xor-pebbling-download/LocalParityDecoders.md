# Local decoders for full paired-XOR images

A raw 2-CNF on disjoint pairs has full image if every independent parity word $p$ admits a satisfying raw assignment. A decoder takes $p$ and returns a candidate assignment to the raw variables. It can fail at some words. A family of decoders covers the image if each word has a satisfying lift from at least one decoder in the family.

## A 2-SAT test for prescribed dependency sets

For each pair $v$ specify a set $S_v$ of visible phase positions including $v$. Require the first raw bit of $v$ to be a function $h_v(p|_{S_v})$ and set its other bit to $h_v(p|_{S_v})\oplus p_v$. Create one table variable per pair and assignment on its visible set. For each raw clause joining pairs $u,v$, enumerate the words on $S_u\cup S_v$. On each such word the raw clause becomes a binary clause, unit, tautology or contradiction over the corresponding table variables. A raw clause contained in one pair only needs that pair's visible set. An explicitly empty clause is handled directly.

This table 2-CNF is satisfiable exactly when some such decoder works at every phase. A model gives the functions, and every visible word extends to an input because the phase domain is the entire cube. For explicit raw input length $L$ and $|S_v|\le d$ this takes $O(2^{2d}L^{O(1)})$ time. A true missing phase forces table unsatisfiability. The converse requires a global decoder, and the gap below holds even if a global choice among several local decoders is allowed. For own-phase-only tables, the four possible functions on one bit are the two constants and the two signed copies. Thus a table solution of that kind is exactly a satisfying product subcube with one raw coordinate fixed per pair.

## An exact covering gap, even with adaptive probes

Fix positive integers $d,m$. Take $m$ independent chains of $d+1$ raw pairs $(a_i,b_i)$, imposing $a_1=0$ within each chain and $b_i=a_{i+1}$ between consecutive pairs. An equality is two raw binary clauses. The raw clause graph is a matching, the image is full, and each phase has a unique lift:

$$
a_i=\bigoplus_{k<i}p_k,\qquad b_i=\bigoplus_{k\le i}p_k.
$$

For each raw output, permit an arbitrary deterministic adaptive decision tree with at most $d$ individual phase probes. The trees may query anywhere in the full input word. Candidate decoders can use different trees and can be selected using the full input. Exactly $2^m$ such decoders are necessary and sufficient to cover the cube.

For the lower bound, let $P_j$ be the parity of chain $j$ and $Z_j$ the decoder's prediction of its last second bit. At a uniform phase word the entire error vector $(Z_j\oplus P_j)_{j=1}^m$ is uniform. To prove this, take any nonempty subset $J$ and run only those predictions. Condition on their joint transcript. The predictions and every queried input bit are fixed on such a transcript, and the other bits remain independent and uniform. The queried coordinates may depend on the answers, but at most $d|J|$ bits were queried. The disjoint target supports have $(d+1)|J|$ coordinates. At least one target coordinate therefore stays free, giving a balanced sign $(-1)^{\bigoplus_{j\in J}(Z_j\oplus P_j)}$. This is the usual decision-tree orthogonality with a higher-degree parity. Every nonempty error character has expectation zero. Expanding the product of the $m$ one-bit correctness indicators gives simultaneous correctness probability $2^{-m}$. A decoder can be fully correct on at most that fraction and the union bound applies even to global selection from the family. [O'Donnell, Proposition 3.16](https://www.cs.cmu.edu/~odonnell/papers/Analysis-of-Boolean-Functions-by-Ryan-ODonnell.pdf#page=74)

For the upper bound, use one decoder for each choice of the prefix parity through position $d$ in every chain. Such a decoder reads at most $d$ bits for every output in the first $d$ pairs. For the last pair use the guessed prefix and read its final phase bit. Every phase has matching guesses in this family.

There is also a pin-free variant with $2d+1$ pairs per chain and no first-bit unit. The XOR of the first and last raw bits is the whole-chain parity in every lift. Run both endpoint predictions as one predictor with at most $2d$ probes. The same character argument gives $2^m$ as a lower bound. For an upper bound fix the raw bit at the boundary after position $d$ to zero. Decode the first $d$ pairs backwards. Predict the next $d$ pairs forwards, guess the orientation just after them, and compute the last pair from the guess and its phase. One guess per chain again suffices. The equality pairs still form a raw matching. Lean verifies cancellation of the adaptive error characters and the exact uniform count for arbitrary error words. [Adaptive character cancellation and uniform count in Lean](AdaptiveParityBalance.lean)

## Scope

Applying the raw path normal form preserves full image and keeps size linear. At its fixed all-even phase of the new relay and clause pairs, every compiled lift restricts to a lift of the original phase. Fixing those auxiliary coordinates and any unused phases in each output's decision tree cannot increase its number of probes. The exponential lower bound therefore also applies to unit-free instances whose raw clauses are all order implications on paths of at most three variables. This is a limitation on locality of output probes. The same chain lifts can be computed by small circuits that read the full phase word. [Raw path normal form](RawPathNormalForm.md)
