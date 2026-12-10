# Rank-three packets from a low quadratic term in the width-32 core

Consider the independent-overwrite core with a control bit and a raw four-bit register. After its first physical letter use the [canonical shortening](high-rank-feedback-fibres.md) to three register bits \(y=(y_1,y_2,y_3)\). On sign \(e=B(t)\) the shortened update is active when \(y_1=e\). It preserves control \(c\), shifts, and appends
\[
 J(t-1)+C c+\lambda_1y_1+\lambda_2y_2+\lambda_3y_3 .
\]
On inactivity it writes \(c'=1-e\) and \(y'=c^3\). Here \(B\) is affine in binary address, \(C,\lambda_1,\lambda_2,\lambda_3\) are fixed bits, and \(J\) has degree at most two. The raw feedback at time \(t-1\) can be reconstructed from the upper output of that letter, so the formula for the shortened step applies after the first physical letter of every packet.

Suppose the least supported sign bit has weight two and the next supported bit has weight \(R\ge8\). Then every aligned packet of a power-of-two length \(L\le R\), divisible by four, has strictly alternating internal singleton runs of length two. Actual doubled runs may cross packet boundaries.

Let \(p\) be the least number of lowest address bits of \(J\) containing a nonzero homogeneous quadratic monomial. Set \(P=2^p\). We give rank-three packets in either of these regimes:

- If \(R\ge4P\), use \(L=4P\).
- If \(P\ge32\) and \(R\ge P\), use \(L=P\).

The first regime also handles the small \(P\) excluded by the second. Interpret missing next sign support as no restriction on \(R\) within the queried clock cube.

## Force every trajectory into one of three tracks

In a strictly alternating singleton region the three normal tracks are fixed control \(0\), fixed control \(1\), and control changing at every run boundary. A failure in sign \(e\) with old control \(1-e\) writes the uniform queue \((1-e)^3\), locking to the end of that run. At the next run of sign \(1-e\), the first two old head bits agree and the queue still has head \(1-e\) at the following boundary, since there were fewer than three shifts. Thus the trajectory remains on its fixed-control track. A failure at old control \(e\) writes control \(1-e\) and queue \(e^3\). The remaining at most one shift in the current run cannot remove the old sign from the head. At the next boundary the control is the new sign and the old head is wrong, so it changes again at the first step. This is the toggling track.

The exact raw state of a track at a requested late layer is independent of the position of its first failure. More precisely, if it has taken the first step at the next run boundary after that failure, the two same-track paths have coalesced. The toggling track both fails and resets at that next boundary. The fixed-control track enters that boundary uniformly, as its previous failure was a same-control reset and remained locked. There are at most two steps from a failure slot to the next run-boundary slot. Once a shortened state is shared, its raw decoration is the same as well.

Consider any trajectory staying active through the steps that test the bits emitted from a prescribed range of previous addresses \(v=t-1\). Its trial queue at emission step \(t\) is
\((B(t),B(t+1),B(t+2))\), because those are its next three tested heads, and the emitted bit must be \(B(t+3)\). Its control has stayed one fixed bit \(c\). Therefore staying active imposes
\[
 J(v)=C c+
 \lambda_1 B(v+1)+\lambda_2 B(v+2)+\lambda_3 B(v+3)+B(v+4).
\]
Here all shifted addresses used in the test remain in the packet. On the packet \(B\) has a fixed phase and depends only on the address bit of weight two. Each displayed shift is affine in the lowest two address bits, since this sign word has period four. Thus the prescribed right side is affine in the two low bits, with a constant depending on control and phase.

For \(L=4P\), choose the full aligned \(P\)-bin of previous addresses \([s+P,s+2P)\) within the packet starting at \(s\). Fixing all higher coordinates leaves the selected homogeneous quadratic monomial nonzero, so the required affine equality fails at some \(v\) in this bin. If the trajectory had stayed active, its incorrect emission at \(v+1\) would be tested at \(v+4\le s+2P+3\). Thus a failure occurs by this bound. Since \(p\ge2\), at least four subsequent slots remain, enough to enter the canonical track before the packet ends. This holds for either control and either value of the packet's common quadratic offset.

For \(L=P\ge32\), the difference from the displayed affine template on the entire feedback cube is a nonzero polynomial of degree at most two. It has support of size at least \(P/4\). One proof is to take a nonzero monomial of maximal degree and successively differentiate in its at most two variables. The result is a constant one, so on each cube of those variables there is a support point. Excluding the final seven previous addresses therefore still leaves a disagreement \(v\le s+P-8\). Its emitted bit is tested by \(s+P-4\) at the latest and there is again enough time for canonicalization. The formula was used only for the tested interior addresses. In either regime the full raw word ends with at most the three canonical images, in both complementary colours.

## Symbolic long packet descriptions

Let \(l=\log_2 L\), and split the clock as high packet index \(H\) and low offset \(u\in\mathbb F_2^l\). Write
\[
 J(H,u)=Q_{\rm hi}(H)+V(H)\cdot u+Q_{\rm lo}(u)
\]
with \(V\) affine. Let \(r\) be the rank of the linear part of the high-to-low mixed coefficient map \(V\). Use the sign phase and at most \(r\) affine coordinates of \(V\) as the packet profile; choosing a basis of its image reconstructs the entire fixed slope vector from these coordinates. The remaining variable label is the single quadratic bit \(Q_{\rm hi}(H)\). The table of rank-three packet maps depends only on this profile and bit.

The number of raw steps per packet need not be polynomial in the explicit input. On the minimal \(p\) low bits, every nonzero homogeneous quadratic monomial uses bit \(p-1\), so the polar rank there is at most two. Enlarging the low field by two bits adds at most four to that rank. In either regime \(Q_{\rm lo}\) therefore has polar rank at most six. After fixing the profile, represent \(Q_{\rm lo}\) as a function of at most seven linear forms using the radical and its complement. Include the now fixed linear term \(V\cdot u\) and the sign bit. Thus the physical sequence inside the packet is a word on constantly many affine clock channels. Its exact product table on the 32 raw states is evaluated by a dyadic straight-line program, memoizing the partial products by remaining dimension and accumulated affine values. The complete image is then obtained by evaluating all 32 inputs. For clipped endpoint packets the high index is fixed, and the same straight-line program evaluates their clipped intervals after dyadic decomposition. Neither case scans all \(L\) slots.

The [adjacent quadratic event compiler](constant-profile-quadratic-bridges.md) evaluates the rank-three packets in total time \(2^{O((r+1)^2)}N^{O(r+2)}\), including table enumeration, where \(N\) is the explicit decoder and binary address description length. This is polynomial for bounded mixed rank \(r\), quasipolynomial for \(r=O(\log N)\), and allows exponential \(L\) in either range. In particular the direct finite-packet version is polynomial for constant \(p\), as then \(r\le p+2\). The next section gives a separate NP-oracle bound when \(r\) is unbounded. For high-polar clock cubes the canonical representation follows from the [fiber theorem](high-rank-feedback-fibres.md), and below that threshold the [low-polar compiler](low-polar-full-decoder.md) applies. Valid clock pieces shorter than the required packet scale can still be evaluated by the clipped affine-word algorithm when their sign is strict on that piece. This partial compiler does not cover all width-32 independent-overwrite clocks.

## An NP-oracle upper bound at arbitrary mixed rank

Keep the same packet-scale hypotheses but allow \(r\) to be unbounded. The scalar [rank-stable fold theorem](one-channel-affine-fold.md) applies with \(H\) as the parameter. Absorb the fixed low quadratic into the constant number of linear channels from its polar decomposition, as above, and include the affine sign. At a low clock bit the only affine variable shift is the scalar mixed coefficient in \(J\); the other profile shifts are fixed. The raw width is 32 and the palette has constant size. The fold's total rank-drop bound is therefore an absolute constant. For each exact packet transformation it yields a polynomial-size list of affine cells in \(H\), each intersected with one level set of \(Q_{\rm hi}\). Constructing this list does not use enumeration of \(2^r\) profiles.

For any two specified packet tables, their occurrence at \(H,H+1\) in a binary interval is decidable in polynomial time. Enumerate a pair of cells and the carry position for \(H+1\). The unchanged high bits are copied into both addresses and the others are fixed by that carry. The two tested restrictions of \(Q_{\rm hi}\) have the same pure quadratic part in the free bits, so their difference is affine. The interval bounds split into dyadic cubes and the final affine equations with one quadratic equation can be solved in polynomial time.

Each packet image has at most three points. Pad it to three by repeating its largest point and encode outputs by their least ordinal. Therefore two adjacent packet tables determine a nondecreasing bridge on three ordinals, and these bridge types have polynomial-time interval occurrence searches by the preceding method. A bridge of rank three is the identity. Find the latest rank-one bridge in polynomial time, if any, and start the remaining product at its constant image. The remaining nonidentity bridges have rank two. An NP test can guess two such bridges in stated binary bounds, verify their tables and that no nonidentity bridge lies between them, and check if the later bridge merges the earlier two-point image. Binary search identifies the last such merging pair. The remaining rank-two bridges preserve the two increasing ordinals, which gives the final state. Thus the trajectory is uniformly computable in \(\mathsf{FP}^{\mathsf{NP}}\) with no bound on \(r\) under the packet-scale hypotheses. Clipped endpoints use the symbolic packet evaluator. This argument does not yield an oracle-free bound for arbitrary mixed rank.

## An obstruction when the strict low feedback is affine

Both complementary colours can preserve four distinct states indefinitely in a long strict region. Take \(B(t)\) to be the bit of weight two, \(C=1\), and \(\lambda_2=1,\lambda_1=\lambda_3=0\). Choose \(J\) constant on the packet, with its two possible values. Along the periodic ideal queue \((B(t),B(t+1),B(t+2))\), the shifted head condition is \(B(t+3)=1+B(t+1)\). Thus the ideal trajectory is active at every step precisely for the control \(c=1+J\). The three canonical tracks persist alongside it. At each singleton boundary with new sign \(e\), the ideal queue is \((e,e,1-e)\) with head \(e\); the matching fixed-control track is uniform \(e^3\); the two other canonical tracks have the wrong head and distinct controls. All four states differ. The construction has genuine joint degree two: choose the canonical feedback as \(J(t)+c'+y'_2\), i.e. the quadratic clock bit plus the indicated two upper output coordinates. It preserves order because the last bit depends on the upper output. A pure quadratic term on free clock coordinates above the packet address can have arbitrarily high polar rank while giving both constant colours within each of the aligned packets. Thus increasing strict packet length alone cannot force rank three in both colours.

The arguments in this note are textual.
