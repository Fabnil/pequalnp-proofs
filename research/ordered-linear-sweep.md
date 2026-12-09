# Linear-width binary compilation with linear-length macros

For each \(m\ge1\), there is an ordered chain on \(11(2m-1)\) points with two nonidentity nondecreasing maps, fixed independently of the original transition sequence. Every nondecreasing self-map of an \(m\)-point chain has a dense binary macro of the same padded length \(O(m)\). The macro agrees with the original map on a fixed embedded copy. A prefix of the same length aligns the entire compiled chain with that copy. The complete product preserves its image and rank, and the allowed coherent-cut labels on the embedded states agree with those of the original graph at every old layer. The compiler needs \(O(\log(m+1))\) evaluations of one old map to determine the letter at a given binary address.

## A sweep over the source and output chains

Put \(b=m-1\), and work on the ambient chain \(\{0,\ldots,2b\}\). The source chain is embedded as \(e(x)=b+x\). Use three fixed nondecreasing maps.

\[
A(y)=\begin{cases}y&y\le b,\\y-1&y>b,\end{cases}
\qquad
B(y)=\begin{cases}\max(0,y-1)&y\le b,\\y&y>b,\end{cases}
\qquad U(y)=\min(2b,y+1).
\]

The point \(b\) is shared by the two intervals. Each \(A\) moves the next source state to \(b\), keeping the accumulated outputs fixed. Each \(B\) moves the accumulated outputs one position left, keeping the remaining source states fixed. The positions of processed states encode the gaps between their target values. Equal target values merge at \(b\).

Start with source \(0\) at \(b\). For \(i=1,\ldots,b\), in order, apply \(B^{f(i)-f(i-1)}\) and then \(A\). After step \(i\), the source trajectory from \(j\) has position
\[
\begin{cases}
b-(f(i)-f(j)) & j\le i,\\
b+j-i & j>i.
\end{cases}
\]
At \(i=0\) this is the initial embedding. To advance the invariant, the copies already processed lie at or below \(b\), and the new displacement stays within the chain because \(0\le f(j)\le f(i+1)\le b\). The next source is at \(b+1\) before \(A\). It becomes the new output at \(b\). Sources still waiting stay above \(b\), which gives both branches of the invariant. After the last source, \(U^{f(b)}\) converts every position \(b-f(b)+f(j)\) into \(e(f(j))\). The length is \(b+f(b)-f(0)+f(b)\le3b\). Identity pads this word without affecting its action. [Lean proof of the invariant, realization and padding](OrderedLinearSweep.lean) · [Axiom audit](ordered-linear-sweep-audit.log)

For alignment, chronological \(BA\) is the whole-chain down shift \(y\mapsto\max(0,y-1)\). Thus \((BA)^bU^b\) realizes \(y\mapsto\max(b,y)\) in \(3b\) moves and fixes every embedded state. [Lean proof of the retraction](OrderedLinearSweep.lean)

## Fixed binary alphabet and local addressing

Use the [catalogue compiler](ordered-two-letter-compilation.md) on the constant five-entry catalogue \(\mathrm{id},A,B,U,\mathrm{id}\), with ambient width \(2m-1\). The resulting ordered chain has \(11(2m-1)\) points. Its two maps include one extensive and one reductive map. Each 16-letter macro uses both maps. The last catalogue entry gives an alignment macro onto the ambient chain. A first block executes this alignment macro and then compiles \((BA)^bU^b\). Pad this block and each subsequent old transition with the dense macro for identity until all blocks have \(16W\) binary letters, where \(W\) is the least power of two at least \(1+3b\). For \(m=1\), \(W=1\), and the first block consists of the catalogue retraction alone. An old transition consists of one identity macro.

At a given slot of an old-transition block, the high clock bits identify the old map \(f\), and the low bits give the outer macro slot and an inner slot index. In the sweep part, \(A\) occurs at the one-based positions
\[
p_i=i+f(i)-f(0),\qquad 1\le i\le b.
\]
These positions are strictly increasing. Query \(f(0)\) and \(f(b)\) to locate the sweep and lift segments. In the sweep, binary search for the current slot among the \(p_i\). Membership gives \(A\), and nonmembership gives \(B\). Use \(U\) in the lift segment and identity after it. This uses \(O(\log(m+1))\) local point queries to \(f\) and polynomial bit complexity in the original address lengths, the width's bit length and the old evaluator size. The five catalogue entries are fixed state operations, so their evaluation never queries \(f\). The prefix's alignment slots are given by parity and comparison. The outer slot is then decoded into either of the two compulsory letters. The time address has \(O(\log(m+1))\) added bits and the state address has \(O(1)\) added bits. Given a circuit for \((t,i)\mapsto f_t(i)\), the binary search can be unrolled into a polynomial-size circuit for the new indexed evaluator.

## Product image and cuts

Write \(\widehat e\) for the composition of the source and ambient embeddings. The two alignment macros together define a retraction onto \(\widehat e(Q)\). As a map to the source chain, write it \(\pi\), so \(\pi\widehat e=\mathrm{id}_Q\). For an original product \(F\), the new full product is \(\widehat e\circ F\circ\pi\). Its image is exactly \(\widehat e(F(Q))\), preserving rank even for an empty old word.

The compiled graph has the embedded start set at its initial layer and the embedded forbidden set at its final layer. Since the prefix fixes the embedded states, a compiled cut restricts to an old cut at the embedded layer boundaries. Forward closure of the restriction follows by propagating through each block. Conversely, keep the old selected states at the embedded boundaries. At each intermediate layer use the images of the selected states at the preceding boundary under the partial block. Use the old initial selected set at the start of the prefix. It has the same embedded image at the end of the prefix. Forward closure within each block follows by composition. At entry into the next boundary it follows from the old closure. Hence every allowed label pattern at the old addresses extends, preserving the labels forced in both directions.

## Consequences and bounds

The [quantified readout](ordered-quantified-probes.md) and [ordered replay](ordered-rank-replays.md) require \(O(k)\) ordered states for \(k\) quantifier blocks. The compiler gives a dense two-letter implementation with \(O(k)\) states, \(O(k)\) binary letters per old transition and exact preservation of product rank. On a uniform fixed-prefix quantified family, there are polynomially many old catalogue entries and slots. A constant-depth lookup indexed by the old catalogue entry and the new slot implements the local selector, using the existing constant-depth old selector. Thus the shared-graph PSPACE-complete forced-probe family retains polynomial-length addresses and constant-depth local evaluation with linear width in the quantifier count. In particular its rank-one reset still gives rank one. Fixed-threshold rank and fixed-rank trajectory reductions inherit the same width bound from the corresponding original constructions. [Earlier quadratic-width binary application](ordered-two-letter-compilation.md) · [Quantified formula completeness](https://people.csail.mit.edu/meyer/meyer-stockmeyer-word-probs.pdf)

Both linear scalings are necessary for a universal compiler. When the old map is identity, its \(m\) distinct outputs require at least \(m\) states. With a pair fixed for the whole \(m\)-state chain, each binary word realizes at most one map on the given embedding. There are \(\binom{2m-1}{m}\ge 2^{m-1}\) nondecreasing maps. The inequality follows by independently choosing \(f(i)\in\{i,i+1\}\) for \(0\le i<m-1\) with \(f(m-1)=m-1\). Words of length at most \(L\) total \(2^{L+1}-1\), so some map needs length at least \(m-1\). This lower bound applies even when different old maps get different word lengths.

Lean verifies the ambient monotone letters, chronological composition, the sweep invariant, the complete compiler and its fixed-length padding, and the alignment retraction. The prior Lean catalogue theorem supplies the outer finite construction. Binary addressing, the transport of cuts, the quantified application and the counting bound are given above as mathematical arguments.
