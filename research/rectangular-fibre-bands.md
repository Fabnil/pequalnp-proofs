# A shift structure for bounded-fibre decoders without closed prefixes

Let \(F(t,x)\) be a word of nondecreasing maps on the full numerical chain of \(s\)-bit states. An address \(t\) is binary. Each row is an explicit multilinear polynomial of joint degree at most \(d\) over \(\mathbb F_2\). At every legal address each fibre of the full map has size at most \(K\). The constants \(d,K\ge1\) are fixed. Rows and raw state bits are numbered from most to least significant.

**Theorem.** On each aligned binary cube of legal addresses there is a set of at most \(C(d,K)\) exceptional rows, computable in time polynomial in the decoder description. Each component of the other rows is a contiguous band. At every raw state and clock value its rows share a signed shift \(a\), so row \(j\) copies \(x_{j-a}\). This choice reads only the clock and a prefix ending within a constant distance of the band's upper end. The delay satisfies \(a\le\lfloor\log_2 K\rfloor\). For \(d\ge2\) one can take \(a\ge-(d-2)\). In particular, at degree three only a one-position left shift can persist along a long band. The statement holds without a common closed-prefix partition.

The construction extends the [bounded block-triangular argument](bounded-fibre-block-triangular.md). There the shifts are nonnegative and one can evaluate the bands in order. The negative shift here can read the next lower part of the state. The structural theorem applies to all words under the two promises above. It leaves the time complexity of that remaining feedback open.

## Rectangular projections of fixed offset

Put \(c=d-1\) and assume \(s>c\). Widths with \(s\le c\) can mark all rows. By the [ordered rectangular influence bound](ordered-rectangular-influence.md), the first \(i\) output bits depend only on the first \(i+c\) raw bits for \(1\le i\le s-c\). Write \(P_i\) for this rectangular projection. Let \(P_0\) read the first \(c\) input bits and output the empty prefix. These are nested in the sense that dropping the last output bit of \(P_{i+1}\) agrees with \(P_i\) on the shortened raw prefix.

Every fibre of every \(P_i\) has size at most \(M=K2^c\). Indeed its raw prefixes of length \(i+c\) each have \(2^{s-i-c}\) extensions, all mapping to a single output block of size \(2^{s-i}\). Draw a uniform raw state. At depth \(i\) let \(C_i\) be the size of the fibre containing its raw prefix for its output prefix. In a parent fibre of size \(C\) at depth \(i-1\), the two child sizes \(m_0,m_1\) sum to \(2C\). They include zero when a child is absent. Conditioned on the parent, the child visited by a uniform raw state is sampled in proportion to its size. The expected increase is

\[
\mathbb E[C_i\mid \text{parent}]-C=\frac{(m_0-C)^2+(m_1-C)^2}{2C}.
\]

An unequal split therefore contributes at least \(1/M\) to this conditional increase. Since \(C_0=2^c\) and \(C_i\le M\), the sum over depths of the probabilities of visiting an unequal split is at most \(M(M-2^c)\). This also holds after sampling the clock uniformly on an aligned cube. [Lean potential](PrefixFibrePotential.lean)

## The local copy test

Choose a constant \(L>\lfloor\log_2 M\rfloor\) large enough that an output subtree with \(L\) balanced levels cannot begin with an odd factor in its fibre size. The [division parity argument](bounded-fibre-block-triangular.md#balanced-lookbacks-force-local-copies) applies unchanged. Over \(L\) balanced levels with starting fibre size \(C\), the raw prefixes are consecutive and the normalized output is \(\lfloor v/C\rfloor\) on \(0\le v<C2^L\). If \(C=2^b u\) with \(u\ge3\) odd, restrict to the first raw ancestor prefix and to \(v=2^b z\). With enough free low bits, the last output bit has an odd truth-table weight on a cube of dimension greater than \(d\), contradicting its degree. The constant \(L\) from that argument with \(M\) in place of \(K\) suffices.

For \(L\le j\le s-c\), consider the subtree from output depth \(j-L\) to depth \(j\) at the raw point under consideration. Call it good if all splits in that subtree are balanced, including splits off the point's own path. Then \(C=2^\ell\) for \(0\le\ell\le\lfloor\log_2 M\rfloor\), and the last output bit is the raw bit at index \(j+c-\ell\). Subtracting the raw ancestor's base changes the input by a multiple of \(2^L\) before division, which has no effect on this bit since \(L>\ell\). The same copy identity holds after toggling any of the candidate source bits, because all of them follow the fixed ancestor input prefix of length \(j-L+c\). Consecutive good lookbacks have the same \(\ell\) at any common raw point since they overlap on the raw path and the fibre size is constant on the balanced part of that path.

Let \(U_i\) be the event that the raw path visits an unequal split ending at depth \(i\). If a size-\(L\) lookback is bad, one of its unequal-split witnesses is on at least \(1/(M2^L)\) of the raw extensions from its root. This is because the parent of that witness is reached by at least one of at most \(M2^L\) equiprobable raw prefixes at its depth. Summing over lookbacks charges any given depth at most \(L\) times. Consequently the sum of the probabilities of bad lookbacks over all \(j\) is at most

\[
Q=M2^L L\sum_i\Pr(U_i)\le M2^L L\cdot M(M-2^c).
\]

Set \(H=\lfloor\log_2 M\rfloor\) and \(D=\max(d,2(d-1))\). Define \(A_{j,\ell}=\partial_{x_{j+c-\ell}}F_j\) for \(0\le\ell\le H\). Mark all rows outside the lookback range, and within it mark row \(j\) if any of the following identities fails:

\[
1+\sum_\ell A_{j,\ell}=0,\qquad
A_{j,\ell}A_{j,\ell'}=0\ \ (\ell<\ell'),\qquad
F_j+\sum_\ell A_{j,\ell}x_{j+c-\ell}=0,\qquad
A_{j,\ell}+A_{j-1,\ell}=0.
\]

Only test the last identity when \(j>L\). The polynomials have degree at most \(D\). They vanish wherever the lookback at \(j\) and the preceding lookback, when needed, are both good. A nonzero tested polynomial has support density at least \(2^{-D}\) on the joint cube, so at most \(c+L-1+2^{D+1}Q\) rows are marked. These failures are found by coefficient tests. On any contiguous unmarked band \([a_0,b_0]\), the indicators are one-hot and identical across rows. The common indicators can be computed from the first row's derivatives, so they read only through input \(a_0+c\). The shift is \(a=\ell-c\), with \(a\le\lfloor\log_2 K\rfloor\).

## The maximal left shift fills all available projected output pairs

Take \(c\ge1\) and fix a legal clock value. Suppose some point of a clean band uses \(\ell=0\). For every row \(j\) of this band the derivative in raw bit \(j+c\) is then nonzero. This bit cannot affect higher output rows, by the rectangular influence bound. At depth \(j\), the derivative is a state polynomial of degree at most \(c\) on the first \(j+c-1\) raw bits. It is nonzero on at least \(2^{j-1}\) assignments to those bits.

Every such assignment yields a pair of consecutive \(P_j\) inputs whose first \(j-1\) output bits agree and whose final output bit increases. Its two outputs are therefore consecutive even and odd integers. Distinct pairs use disjoint output values by numerical order, since an odd upper endpoint cannot equal the next even lower endpoint. There are at most \(2^{j-1}\) such pairs in a \(j\)-bit output. Hence the active pairs occupy all of the output pairs in order. [Lean exhaustion and span](RectangularPairGap.lean)

The common derivative for \(\ell=0\) ignores every input bit beyond \(a_0+c-1\), since it is the derivative of \(F_{a_0}\) in bit \(a_0+c\). Its support is proper since \(c\ge1\) and only \(2^{j-1}\) raw pairs can be active. Take an input prefix of length \(a_0+c-1\) on which it is zero. At depth \(j\), this prefix gives an inactive interval of \(2^{j-a_0+1}\) consecutive raw prefixes of \(P_j\). It includes no active pair and lies between consecutive active pairs or before the first or after the last one. Its projected outputs lie between the surrounding active endpoints, hence use at most two consecutive output values. Each can have only \(M\) preimages. Thus \(2^{j-a_0+1}\le2M\) and the whole band has length at most \(\lfloor\log_2(2M)\rfloor\).

Absorb bands of at most that length into the exceptional set. The number of bands was already bounded, so this increases the row budget only by a constant. On all remaining bands the derivative in the deepest candidate bit is zero. The common shift choice in a remaining band reads only through \(a_0+c-1\), and the deepest shift is now \(a=-(c-1)\).

The left shift by one really is possible on long bands at \(d=3,K=2\). For \(N=2^s\), use the three regions \(x<N/4\), \(N/4\le x<N/2\), and \(x\ge N/2\) with outputs \(2x\), \(x+N/4\), and \(3N/4+\lfloor(x-N/2)/2\rfloor\), respectively. These are ordered, have fibres of size at most two and are selected by the two high raw bits. Each branch's bit formulas are affine on its region, giving total state degree at most three. In the first region, all interior rows copy the next lower bit. This example fits the signed-band structure and has no common block decomposition with a fixed bound on block size as \(s\) grows.

Lean verifies the local potential and dyadic alignment in the companion file, and the finite pair exhaustion and span bounds here. The coefficient tests, probability charge and structural conclusion are proved in the text. [Audit](rectangular-pair-gap-audit.log)
