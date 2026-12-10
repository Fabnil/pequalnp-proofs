# Exact rank without a new physical clock mode

The [degree-five compiler](joint-degree-five-pspace.md) has a second way to retract its entire physical chain. Change the two identical marker normalizations in validation to the same ordered quadratic map below. The change preserves the algebraic cancellation of the mode selector. A leading logical identity letter then retracts the physical chain onto the canonical codes. This alternative keeps the arithmetic schedule and the number of physical mode bits unchanged.

## One quadratic clip

Pad the logical width to \(M=2^B\) and use \(2p+2\) physical bits as in the original compiler, where \(p\) is a power of two with \(2^{p-2}\ge 2M+2\). Write \(K=B+2\), and split the physical state as \(2^K H+y\), with \(0\le y<2^K\). The low field consists of a \(B\)-bit work value, a marker \(b\) and scratch \(s\). Define the clip by
\[
 H'=\lfloor H/2\rfloor,\qquad
 y'=\begin{cases}
 2\lfloor y/2\rfloor+(\lfloor y/2\rfloor\bmod 2),&H\ {\rm even},\\
 2^K-1,&H\ {\rm odd}.
 \end{cases}
\]
On an even high field the low operation just duplicates the marker into scratch. If two high fields merge, the higher source is the odd one and its whole low field is saturated. The map therefore preserves numerical order. In bits, each low work bit and the marker are OR-ed with the removed high bit, and the final scratch is the new marker. The high field is a shift, so the entire map has degree at most two. On \(H=0\) it agrees exactly with the old marker normalization. [Lean](ValidationPrefixClip.lean) · [Audit](validation-prefix-clip-audit.log)

In validation leave the 00 and 01 stages unchanged. In phases 10 and 11 execute \((M_\beta,\mathrm{clip})\) and \((N_\beta,\mathrm{clip})\) respectively. The same clip occurs twice in the eight-slot table. Thus its homogeneous quadratic contribution to the cubic phase coefficient cancels, exactly as for the original normalization. On any encoded logical trajectory it has the same effect as that normalization. The old four-stage arithmetic, its order proof and its one-bit selection remain valid.

## The high prefix vanishes

The guards preserve the work field, including \(H\). In the pad stages the three-bit pad plane is at physical positions \(p+1,p,p-1\). It belongs to the high field because \(p-1>K\). Let \(D=2^{p-1-K}\) be the place value of the bottom of that plane in \(H\). Write
\[
 H=8D T+D v+\tau,\qquad 0\le v<8,\quad 0\le\tau<D.
\]
Each pad leaves \(T\) alone, replaces \(v\) by its pad table value and retains or clears \(\tau\) as before. Each clip then halves this high field, so the new \(T\) is \(\lfloor T/2\rfloor\). Initially \(T\) has at most \(p\) bits. Hence at the first \(N_\beta\) stage we have \(T=0\) and \(H<8D\).

- For \(\beta=1\) the table \(N_1(v)\) is pointwise at most \(v\). Clearing the tail can only reduce the result, so the \(p\) clips in that stage bring \(H\) to zero, using \(8D\le 2^p\).
- For \(\beta=0\) one \(N_0\) and clip changes \(H<8D\) to \(H<4D\), since the largest table value is six. A second changes \(H<4D\) to \(H<2D\), since all four corresponding table values are at most two. With \(D\le H<2D\), input plane value one maps to two and clears the tail. The clip gives exactly \(D\), which is then fixed. With \(H<D\) the pad retains the tail and the clip halves \(H\). Since \(D\le 2^{p-3}\), the final value after all \(p\) repetitions is either zero or \(D\). In the next \(M_0\) stage, input \(H=D\) first becomes \(D/2\), using \(M_0(1)=1\) and the cleared tail. Subsequent \(M_0\) and clip slots halve it to zero.

Thus \(H=0\) after at most two full challenge cycles, in either direction. Once zero, it stays zero during the remaining validation phases. Use two ignored high bits in the challenge field. This repeats the full cube of unit challenges four times and leaves a whole repetition after \(H\) has vanished. At that point validation follows its original marker rule. If there is a failed trace equation, at least one of those remaining challenges writes the unmatched marker. The normalization on each \(H=0\) boundary supplies the scratch expected by the next challenge.

## Full image and transferred rank

Before the desired logical word prepend one logical identity letter. All its factor slots reject every trace in both directions. On an arbitrary physical start, its first validation reaches \(H=0\), after which every attempted move is suppressed. The work value is now in \(0,\ldots,M-1\). On a canonical start \(4w+3\), the work value \(w\) was preserved throughout. At the end of the identity letter the last direction is downward and the marker and scratch are both one. Its physical image is therefore exactly the canonical codes, and it fixes them pointwise.

If the original width is smaller than \(M\), a following logical letter sends the excess logical states to the last original state and fixes the old chain. Both preliminary logical letters are compiled by the same degree-five trace decoder. For a literal probe address they can occupy an aligned initial sector in the old clock evaluator, with identity and padding collapse repeated as necessary. This costs no additional selector in the physical ANF. The complete word preserves rank, safety and both forcing witnesses. The algebraic degree, state width and literal-probe guarantees of the main construction all hold here. The full convergence step is a written argument using the pad tables. Lean checks the order, high shift and low normalization identities of the new physical letter.

