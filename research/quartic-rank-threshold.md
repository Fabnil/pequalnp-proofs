# PSPACE-complete full-chain rank one versus two at joint degree four

For a succinct word of total nondecreasing maps on a full numerical binary chain, testing whether its product has rank one is PSPACE-complete at joint algebraic degree four, even under the promise that the full product rank is one or two. The reduction uses polynomially many raw state and clock bits. Its physical width can be exponential. For every fixed \(r\ge1\), rank at most \(r\) is also PSPACE-complete at this degree.

The construction uses the [guarded quartic rising packet](./quartic-guarded-up.md) and its [rank-one prefix](./quartic-rank-one-prefix.md). Write \(M=2^p\), \(B=M/16\), \(N=2^{2p+2}=4M^2\), with \(p\ge4\) a power of two. The packet's raw state is \(x=8w+4v+2b+s\). Its clock has execution and dummy bits \(u,\rho\), trace flag \(q=Q\), and work flag \(S\). The canonical code of \(w\) is \(8w+4\).

## The second track costs one additional raw bit

Add a high lane bit \(\lambda\), so the full physical state is \(\lambda N+x\). The blockwise base decoder preserves \(\lambda\) and applies the old packet to \(x\). Add one leading clock sector bit \(\eta\).

- In sector \(\eta=0\), use the rank-one prefix separately in each lane. It sends all raw states onto the two distinct states \((0,4),(1,4)\).
- In sector \(\eta=1\), use the ordinary packet except at each \(R'\) letter. There replace \((\lambda,R'(x))\) by \((0,\lambda N/2+R'(x))\). The output of \(R'\) is at most \(N/2-2\), since it is \(8\lfloor x/16\rfloor\) plus a low triple at most six. Thus the two lane images are ordered in disjoint halves. Within each lane the transfer preserves order. Once \(\lambda\) becomes zero it stays zero and all later letters act exactly as the ordinary packet.

Let \(F\) be the blockwise decoder and \(\chi_L,\chi_R\) the old degree-two phase selectors for \(L',R'\). Write \(\Delta_L\) for the state-affine difference from the rank-one prefix and \(\Delta_R\) for the affine vector with \(\lambda\) in the lane and highest local output rows and zero elsewhere. The new joint polynomial is
\[
F+(1+\eta)\chi_L\Delta_L+\eta\chi_R\Delta_R.
\]
Each added term has degree at most four. This gives one explicit decoder on the full raw state and clock cubes. There is no further phase selection for the sweep below.

## The lane transfer and its fixed anchor

In the very first main packet, \(u=\rho=q=S=0\). In the matching lower lane the real validation retains code 4. For the upper lane, the four phase boundary values are
\[
(1,8M),\qquad(0,4M+6),\qquad(0,N-2),\qquad(0,2M).
\]

For phase 00, the first emitted bit is the old marker one and all later emitted bits are zero. The hole at \(p-1\) puts this one exactly at position \(p+3\), giving local value \(8M\) and unchanged lane. In phase 01 the first \(C'\) fixes \(8M\), and the first \(R'\) gives \(4M\) and transfers the lane into the local highest bit. During the remaining \(p-1\) pairs, this inserted bit stays above the carry plane and descends to position \(p+2\). The original bit at \(p+2\) descends once to \(p+1\), is lowered one extra position by \(C'\), and reaches position three just before the final \(R'\). That \(R'\) writes low triple six. This gives \(4M+6\).

In phase 10 the leading bit at \(p+2\) stays above the copy plane. Each left shift raises it once until it reaches the highest bit. The last left shift saturates, so the result is \(N-2\). In phase 11 the first right shift gives \(N/2-2\), and the carry with adjacent pair \(11\) gives \(N/2-2M\). More generally, after \(j\) right/carry pairs the result is \(N/2^j-2M\). The next right shift gives a word whose carry pair is \(11\), whose lower tail is zero, and whose carry clears the pair's lower bit. This proves the formula through \(j=p\), when it gives \(2M\).

Use two ignored low challenge bits, so the first three real validation packets have \(q=S=0\) and \(u=\rho=0\). The next two send \(2M\) to \(M\) and then \(M/2\). For input \(2M\), the first left/copy phase raises the bit at \(p+1\) by \(p\) places. Phase 01 returns it to \(p+1\). The carry acts above a zero pair at every step of that phase. Phase 10 raises it back to the highest bit and phase 11 lowers it, with the final \(C'\) moving it one extra bit into position \(p\). For input \(M\), the first left/copy phase similarly raises the bit at \(p\) by \(p\) places. The last \((C',R')\) of phase 01 moves the descending bit one extra position into \(p-1\), giving \(M/2\), and the last two phases retain that work. These special cases have zero low edits apart from shifts of the tracked bit. The lower track keeps code 4 in all three packets.

The anchor is the whole raw strip \([M/2,M/2+7]\), which represents work \(B\). It is preserved by every complete packet for every choice of flags and mode, and the final all-zero-flag dummy packet sends it to \(M/2+4\). For an input in this strip the first left/copy pair puts ones at positions \(p,p-1\) and clears the lower tail. The higher bit of the copy plane is one on every repetition, so each left/copy pair extends this run upward by one bit. After phase 00 it is \(M^2-M/2\). In phase 01 the upper carry word is \(M/2-1\) and the initial carry is one. The low \(p-1\) emitted bits are zero, the next is one, and the final carry is zero. This returns the work to \(B\), with replaced marker \(\rho\). Edits to the bottom three raw bits never enter a subsequent work read during the right-moving pass.

In phase 10 the hole at \(p\) is zero and the leading work bit, initially at \(p-1\), first moves up twice and then once per repetition. It reaches position \(2p\), below saturation. If \(\rho=0\), the entering marker zero stays unmatched, all emitted marker bits are zero and the last two phases preserve work with zero marker. If \(\rho=1\), the usual dummy recurrence applies: when the entering scratch is zero the first emitted bit is zero, and when it is one the second emitted bit is zero. Thus the addition cannot alter \(w\). The last pair is \((d,1+d)\) with \(d=1+q+S_B\). At the last challenge \(q=S_B=0\), so it is \((1,0)\). This calculation covers all eight incoming raw low flags, since they were cleared during the first left/copy pair.

## The terminal unit move

For canonical work \(w<B\), the first phase of a real packet starts with a zero hole at \(p-1\). Each left/copy or copy/left phase moves the highest bit at most \(p+1\) places. Its initial position is at most \(p-2\), so the phases fit below saturation. The first two phases preserve work in real mode with initial scratch zero and in dummy mode with the existing complementary invariant. In the final carry pass the effective total is at most
\[
4w+2A_1+A_2+A_3\le 4(B-1)+4=M/4<2^{p-1}.
\]
It fits the \(p-1\) digit recurrences. Thus the verified low-bit behavior of the packet holds throughout \(0\le w<B\), including the last commit from \(B-1\) to \(B\). On that commit the three emitted bits are \(111\), giving exactly \(M/4\) as the effective total and \(M/2\) as the raw work code. The work test may change after the increment. The final real guard has marker zero at this rounded level, so its output has zero marker and scratch independently of the new test. All subsequent execution packets see the invariant anchor strip, and the following dummy section ends at \(M/2+4\). This checks the saturated edge and consecutive real/dummy modes without a stricter work bound at the last commit.

## The uniform reduction and its horizon

Start with a [PSPACE-hard succinct ordered threshold-endpoint instance](./ordered-two-letter-compilation.md) at old width \(m\), old horizon \(T\), and a fixed designated start. Add an old constant reset to that start and one old monotone threshold letter which produces logical code zero or one, with one for YES. If necessary pad the old chain to have two codes. Set \(M_{\rm old}\) to its binary padding width. Compile the actual old layers by the moving-offset method, so their last work code is either \(U\) or \(U+1\), for the known last offset \(U=(T+2)M_{\rm old}\). Choose \(p\) a power of two with \(B>(T+3)M_{\rm old}+2\). Then \(p=O(\log((T+3)(m+1)))\).

In the main sector use two high region bits followed by a \(p\)-bit index \(j\), the usual factor index, proposed gate trace, dummy and execution bits, challenge, phase and repetition fields.

| Region | Factor decoder |
|---|---|
| 00 | Reject every trace, allowing the three initial zero-flag packets to form the anchor. |
| 01 | At the actual old addresses, use the original table and ordered factorization. Reject padding indices. |
| 10 | At factor zero, advance exactly work \(U+1+j\) by one if \(U+1+j<B\). Reject other factors. |
| 11 | Reject every trace. |

The last sweep includes \(B-1\). Integer addition and comparison in the sweep use \(O(p)=O(\log B)\) bits. The deterministic factor decoder is polynomial-time on these addresses. Its trace circuit and challenge have polynomial size. The moving-offset formula is evaluated only at actual old addresses in region 01. Padding preserves the work, and the sweep stays in the interval from \(U+1\) to \(B\). The four regions, and the initial separate lane-preserving prefix sector, have aligned binary lengths. The local register, including its lane bit, has \(2p+3\) bits. The decoder expands to polynomially many degree-at-most-four monomials.

At the end of region 00, the two tracks are the designated start with work zero and the anchor with work \(B\). Region 01 simulates the lower track and keeps the anchor. In region 10 the NO trajectory stays at \(U\). The YES trajectory at \(U+1\) follows the successive advances and reaches the anchor. The final zero-flag dummy normalizes the anchor to the same raw state from both paths. Hence the complete raw product has rank one exactly on YES and two otherwise. Both endpoints can be evaluated in reusable polynomial space. Arbitrary rank thresholds use a binary count of the distinct outputs along the ordered list of starts. For rank at most any fixed \(r\), take \(2^d\) ordered copies of the full construction indexed by invariant high bits, where \(2^d\le r<2^{d+1}\). This changes the two ranks to \(2^d\) and \(2^{d+1}\) without changing joint degree.

For an ordered word, rank one is equivalent to its two extreme starts having the same endpoint. This is the usual interval criterion for monotonic synchronization. Ryzhikov and Shemyakov study explicitly given automata and the existence of a synchronizing word. Here the input specifies a particular, potentially exponential word by a joint polynomial decoder. The lower bound comes from how this word is described. [Subset Synchronization in Monotonic Automata, Theorem 2](https://arxiv.org/pdf/1703.06356)

[Lean](./QuarticRankThreshold.lean) checks the global lane-transfer order, the right-letter range, the anchor and terminal flag cases, and the arithmetic bound at the terminal edge. The binary register recurrences and complexity transfer are proved in the text. [Axiom audit](./quartic-rank-threshold-audit.log) · [Replay](./check-quartic-rank-threshold.py) · [Replay output](./quartic-rank-threshold-replay.log)
