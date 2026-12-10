# A polynomial compiler for low-rank clocks in the active overwrite regime

Consider the active overwrite model
\[
(c,y)\longmapsto
\begin{cases}
(c,(2y+a)\bmod 2^w)&\operatorname{MSB}(y)=B(t),\\
(1-B(t),c(2^w-1))&\operatorname{MSB}(y)\ne B(t),
\end{cases}
\]
where \(B\) is affine in the address and \(a\) is the previous value of a quadratic fresh clock \(\tau\). Suppose the polar form of \(\tau\) has rank \(O(\log L)\), where \(L\) is the decoder and state/address description length. There is then a uniform polynomial-time endpoint evaluator and hence a polynomial compiler for suffix-safe cuts. In particular **an affine \(\tau\) works for every affine \(B\)**, with no restriction on the number of midpoint resets, physical width or horizon. [Active-low structure](active-fresh-low-structure.md) · [Threshold inverse](active-overwrite-five-thresholds.md)

## Restrict to the block scale that needs a transducer

If \(B\) is constant, evaluate one constant run. Otherwise let \(M=2^p\) where \(p\) is the least supported address bit of \(B\). Each aligned block of \(M\) addresses has fixed \(B\), and any complete run has length \(M\) or \(2M\). If \(w>2M\), there is at most one middle event in the full suffix, by the short-gap argument. The long-block compiler deals with \(M\ge16(w+2)\) for arbitrary quadratic \(\tau\). It remains to handle
\[
w/2\le M<16(w+2).
\]
In this range a block contains polynomially many letters, and the last \(w+1\) executed inverse letters intersect only constantly many aligned blocks. [Long-block compiler](beta-zero-long-short.md)

## A finite transducer on block labels

Write \(N=2^w\) and process inverse thresholds in reverse time. Outer endpoints are absorbing. At the middle threshold \(N\), consume its reset, set the control half to the current \(B\), and start a fresh payload \(y=N/2\). Keep a flag distinguishing the middle, a payload whose reset is recent, and a mature payload.

For a recent reset keep the number \(j<w\) of payload steps since the reset. The threshold value is then reconstructible by applying the last \(j\) inverse letters to \(N/2\) in its recorded control half. Thus this state requires only the integer \(j\) and access to the last \(w+1\) clock letters. After \(w\) payload steps with no new midpoint, it becomes mature. A mature payload is exactly the binary word \(C\) of the last \(w\) values of \(B\), plus a carry bit \(\chi\). This is the rounded inverse identity. At the next step with old fresh bit \(a_{\rm next}\), compare it to the value of \(B\) from \(w\) steps earlier in reverse time. If they agree the carry stays fixed. Otherwise set the carry to \(1-a_{\rm next}\). This is the last-mismatch rule. Shift the window and classify a resulting endpoint as a middle or absorption. [Carry identity and mismatch rule](identity-shift-rounded-inverse.md)

A block label will specify all its low-offset values of \(B,\tau\). Store constantly many recent block labels, enough to reconstruct the last \(w+1\) executed letters. For the lowest forward address \(nM\) in each block, the old fresh bit is the last value of \(\tau\) in the next older block \(n-1\). Defer this one inverse step until that block's label is read. Then process it first, followed by the body of the newly read block. Its label supplies both the previously pending fresh value and every fresh value in its own body. The pending-step flag and constantly many recent block labels suffice to reconstruct all needed shifted values. One label transition uses at most \(M\) direct inverse steps and arithmetic on \(O(w)\)-bit integers, hence takes polynomial time.

For initialization, evaluate an initial partial block and enough complete letters directly to establish one of the representations above, keeping track of the last midpoint. After \(w\) executed steps there is either an absorbing endpoint, a pending midpoint, a reset of age less than \(w\), or a mature state with carry computable from the actual payload and window. This takes \(O(w+M)\) direct steps if done to the next convenient block boundary, or finishes a shorter interval. Retain the labels of the last constantly many blocks. At the end reconstruct the threshold from the transducer state, handle any pending and clipped boundary steps directly, and use the supplied initial fresh bit for the first forward transition. Evaluate the same rules on all encodings, sending an inconsistent reconstruction or insufficient history to a fixed sink. These local checks take polynomial time and never fail on an initialized trajectory.

If there are \(K\) possible block labels, this transducer has polynomial state count in \(w,K\): it stores a constant number of labels, a control bit, carry or recent-reset age, and finitely many flags. It is a computational transducer; there is no requirement for its coding of states to be ordered.

## Build and evaluate the sequence of labels

A quadratic Boolean polynomial of polar rank \(\rho\) is a function of at most \(\rho+1\) affine forms. A symplectic basis for its polar form writes its quadratic part as a sum of products of \(\rho/2\) pairs of linear forms, with an affine remainder. Include the one affine form for \(B\). Write each such form on \(t=nM+r\) as its high contribution in \(n\) plus its known low contribution in \(r\). The vector of high contributions is the label of block \(n\). Thus \(K\le2^{\rho+2}\), polynomial under the hypothesis. Given a label and a low offset, the values of \(\tau\) and \(B\) are computable directly.

The word of labels over a binary-prefix interval of block indices has a polynomial-size straight-line presentation. At each remaining address-bit depth, keep the current vector of accumulated high affine values. Its two branches are the same construction at the next depth with, respectively, zero or the next coefficient column added. There are only \(O(qK)\) depth-value pairs for \(q\) high address bits. Concatenate the two branches in reverse order when evaluating inverse time. Decompose the block-index interval into a polynomial number of binary-prefix intervals. Compute the action of each nonterminal on the full polynomial-size transducer state set by composing the actions of its child words. This evaluates the entire suffix without reading its exponentially many labels.

Repeating the threshold test in binary search recovers the terminal persistent state. The terminal fresh bit and any invariant high coordinates are immediate, so a polynomial-time terminal predicate gives the canonical suffix-safe cut. The rank promise refers to the supplied polynomial on the full binary address cube. If it is supplied by an evaluation oracle on that cube, recover its coefficients at zero, units and pairs of address bits before computing the polar rank and affine forms.

The result exploits the low polar rank of the clock, not the period or the number of middle events in the induced dynamics. Unrestricted quadratic polar rank is outside this compression. The proof is in text.
