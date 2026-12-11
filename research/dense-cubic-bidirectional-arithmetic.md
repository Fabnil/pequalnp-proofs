# Dense alternating cubic arithmetic with supplied guards

The [even-code bridge](cubic-band-bridge.md) fits a fixed binary clock after changing the compact code between the two directions. The result is a jointly cubic decoder with polynomial physical width that applies an increment or a decrement under a supplied guard. The signs alternate. Inserting a no-op of the opposite sign allows any sequence of supplied signed commands.

## Code and clock

Let \(P\ge4\) be a power of two, \(a=P/2-1\), and \(k+e=2a\), with \(e\ge1\) and \(d=k-a\ge2\). Set \(m=2^k\), \(M=m2^e\), and \(K=m-2^d\). In the work band \(X=2m+w\), use these codes at the canonical boundary:

\[
w_+(u)=2u+1,\qquad w_-(u)=K+2u .
\]

The positive operation requires \(2u+1+\delta<2^d\). The negative operation requires \(\delta\le2u<2^d\). Taking two guard bits above the logical range offers a uniform margin. The raw work width is \(2k+3+e\).

Each clock block has \(P\) left letters followed by \(P\) right letters. Its sign \(\sigma\) is the least significant bit of the block index, with zero for positive. Let \(\rho\) be the highest repetition bit of the right half, zero for its first \(P/2\) slots. Use the right letter with mode bits \((\widehat\sigma,\widehat\rho)=(\sigma+\rho,\rho)\) from the [four-mode family](cubic-band-bridge.md). Thus the lower-tail gate is \(\widehat\sigma+\widehat\rho=\sigma\) throughout. Later right letters reverse the highest tail parity and exchange AND and OR carries.

The canonical layer is just after the first left letter of each block. That letter finishes the bridge from the preceding block. The remaining \(P-1=k+e+1\) left letters expand the work. Of the right letters, the first is preliminary, the next \(2a\) divide the work frame, and the last starts the next bridge. The \(2a\) ordinary letters split into \(a\) early and \(a\) late ones. This uses ordinary binary clock fields for block, phase, and repetition.

## Exact signed work update

Use pad \(2^e-1\) and entering rail \(\delta\) for positive, and pad zero and entering rail \(1-\delta\) for negative. After expansion, \(V=2^e(2m+w)+P_{\rm pad}\). The preliminary right letter sends it to \(M+2^ew+P_{\rm pad}\). It sets a carry \(\delta\) on the positive side and a borrow \(\delta\) on the negative side. Every subsequent right letter has \(h=0\).

For the ordinary positive or negative right arithmetic, the integer potentials in the carry and borrow frames divide by two with floor. The positive potential is \(m(V+B)+(1-B)T\). The negative one is \(m(V-(1-B))\), with residue \(T\) if \(B=1\) and \(m-1\) otherwise. The \(2a=k+e\) divisions would give the compact work \(2m+w+\delta\) or \(3m+w-\delta\), respectively, with \(V=1\) and carry bit zero or one. These are the carry and borrow quotients of the original packets.

The change in the last \(a\) of these ordinary right steps has exactly a known effect. Their input bit \(A\) reads the highest \(a\) bits of the original \(w\) in increasing order of significance. All are zero on the positive code and one on the negative code. The positive carry has cleared by then. Indeed the low \(a\) bits of the preliminary word are \(2^e(2u+1)+(2^e-1)\), and adding \(\delta\) does not overflow those bits by the positive range assumption. The negative borrow has cleared as well. The low \(a\) bits are \(2^e(2u)\), which are at least \(\delta\). Hence throughout the late ordinary steps \((A,B)=(0,0)\) for positive and \((1,1)\) for negative.

On those pairs changing AND to OR or the reverse does not change the carry. The lower tail gate keeps the old tail shifted by one. Only the highest emitted tail bit is reversed at each of the \(a\) late slots. These become precisely the highest \(a\) bits of the final tail. Thus the work before the final right letter is

\[
\begin{cases}
2m+K+2u+1+\delta & \sigma=0,\\
3m+2u-\delta & \sigma=1 .
\end{cases}
\]

At the final slot the modes are \(H_\dagger\) for positive and \(H_*\) for negative. In the two cases the work becomes \(m+\lfloor(K+2u+1+\delta)/2\rfloor\) or \(m+\lfloor(2u-\delta)/2\rfloor\). Supply highest scratch \(\sigma\). The first left letter of the next block then yields \(2m+K+2(u+\delta)\) or \(2m+2(u-\delta)+1\), respectively. These are exactly the next direction's compact codes.

## Scratch initialization and joint degree

For a pure cubic guard supplied with one block of delay, use \(q=e+2\) scratch rails. Put the same pure cubic \(Q\) in the last row of both phases, and use the current sign on all right rows above it. During a left letter below saturation, shift the old rails one position up. On saturation put ones above the same final \(Q\).

The first left letter of a new block consumes the previous sign as its top scratch, finishing the bridge with the correct parity. It shifts the previous \(Q\) into rail \(e\). The first \(e\) rails then all equal the previous sign, giving ones for positive and zeros for negative. Prescribe the previous \(Q\) to be the current block's \(\sigma+\delta\). This does not multiply a cubic by phase. It is an interface with a delayed guard, rather than an assertion that binary successor substitution preserves cubic degree for arbitrary commands. One can initialize the first normalized code directly or supply the preceding half-code and scratch fill. A terminal first left letter finishes the final bridge.

For a synchronous affine or quadratic command, one can also use \(q=e+1\). Fill all right rails with the current \(\sigma\), and fill the final left rail with the current \(\sigma+\delta\). Then the normalizing first left letter writes the new guard directly at rail \(e\). Multiplying its degree-at-most-two row by the phase still fits degree three.

Right scratch is state-independent, so it creates no order issue between equal-work inputs. On unsaturated left inputs an equal-work output fixes \(X\) and the consumed first rail. The other rails are copied in their original order. At the shared saturated output, the saturated prefix is maximal and its final scratch rail equals that of the last unsaturated inputs. Hence all order claims hold on the entire raw chain.

The output width is \(2^{O(P)}\), with \(P=O(b)\) for \(b\) bits of logical work and a fixed \(e\). This is a dense bidirectional arithmetic interface. Computing an arbitrary work comparison and feeding it into this interface remains a separate requirement.

### A fixed logical bit can feed the next command

Number the tail rows from zero at the bottom, and choose one index \(i<d-1\). On every right letter of this alternating schedule, the work output tail bit at index \(i\) is

\[
g_i=(1+B+\sigma)T_{i+1}+(B+\sigma)\sigma.
\]

The formula does not change in the late right half. With the local right phase bit \(s\), replace the common lowest scratch row by \(Q(t)+s g_i\). This has degree at most three. In the right phase \(g_i\) is an output work bit, so the new scratch value is constant on every equal-work fibre. The left phase still uses only the common final \(Q\), so its full raw order proof is unchanged.

The final bridge work is \(m+K/2+u'\) after a positive command, and \(m+u'\) after a negative command, where \(u'\) is the updated logical value. The offset \(K/2\) is divisible by \(2^{d-1}\). Thus bit \(i\) of the work tail in either case is bit \(i\) of \(u'\). After the next first left letter, the bottom read reaches the entering guard rail as before. Prescribing the delayed clock bit as \(\sigma_{\rm next}+\eta\) makes the next command's actual guard \(\eta+u'_i\). The same argument applies to a fixed linear combination of the available bits.

For instance, take the most significant logical bit and put the threshold between its two halves. A positive step on the lower half followed by a negative step on the lower half cancels at every point except the point just below the threshold. That point crosses the threshold on the positive step, then escapes the cancellation. A negative step on the upper half followed by a positive step on the upper half similarly gives the downward adjacent move at the threshold. This produces exact fixed-threshold moves. An arbitrary per-command comparison or an independent switch for dropping the fixed bit is a further requirement.

### A restriction at the final bridge slot

For the \(q=e+2\) interface, suppose the right scratch rows are jointly quadratic before phase selection, apart from arbitrary common pure clock terms. Compare two clock assignments in the same final bridge mode, fixing old scratch and upper work. The clock difference is affine in \(T\), and its tail slopes are independent of the raw carry bit \(B\). In either bridge mode, the inactive carry branch has one work output for all \(T\). On that plateau, the two resulting scratch maps are ordered maps to \(q\) bits. If the affine difference uses tail bit \(j\), number the tail from the top and pin later bits. One of the two maps changes along each of the \(2^{j-1}\) disjoint adjacent pairs. Their combined strict-increase budget is \(2(2^q-1)\), so \(j\le q+1=e+3\). Since the top \(a=e+d\) tail bits of the final compact work are fixed by the sign, for \(d\ge3\) a direct mixed comparison in that slot cannot read the varying work tail. An earlier scratch sample or a changed layout would have to carry this information.

Lean checks both signed normalization equalities, local four-mode order and the fixed-threshold pair updates. The work-potential argument, carry clearance, clock layout and fixed-bit extraction are proved above in text. An independent integer replay checked 20,480 signed commands with delayed supplied guards and another 20,480 with fixed logical-bit feedback. [Lean](CubicBandBridge.lean) · [Axiom audit](cubic-band-bridge-audit.log)
