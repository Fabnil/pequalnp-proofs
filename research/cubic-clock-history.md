# Keeping a work comparison through a dense cubic carry packet

The dense ordered packet can read an arbitrary clock-dependent parity of the work value and keep that sample through its entire right phase at joint degree three. It needs only \(O(\log m)\) extra raw bits when the work range has \(m\) values. Thus the physical width remains polynomial in the work range. The sample is retained below the first scratch bit, which is the bit the current left letter can use.

This uses the register and binary schedule of the [dense cubic packet](cubic-live-transport.md). Let \(p\ge4\) be a power of two, \(m=2^{p-1}\), and \(N=8m^2\). The work state is \(X=2mV+mB+T\) with \(B=0,1\), \(0\le T<m\), \(h=[V\ge2m]\), and \(A=V\bmod2\). Write \(V_i\) for bit \(i\) of \(V\) from the bottom. The work has \(2p+1\) bits. Add \(q\ge2p-3\) raw scratch bits, numbered from zero at the most significant, and use the first scratch bit \(s_0\) in the ordered left letter \(L_{s_0}(X)=\min(2X+s_0,N-1)\).

## A common carry kernel

The right letter uses the ordinary \(F\) in the low half, with \(V'=\lfloor V/2\rfloor\). In the high half use \(D\) with \(V'=V-m-A\). In both halves use the same carry and tail outputs

\[
B'=AB,\qquad T'=(m/2)(A\mathbin{\mathrm{xor}}B)+(1-B)\lfloor T/2\rfloor.
\]

Subtracting \(m\) in the high half is the affine upper-word relabeling of the dense packet. Subtracting \(A\) additionally clears its least bit. The complete difference between \(D\) and \(F\) is affine. Hence selecting by raw \(h\) is spatially quadratic, and selecting the left or right letter by the existing phase bit is jointly cubic.

For both halves, the ordered quadruple of \((A,B)\) values has consecutive carry and tail ranges

\[
(0,[0,m/2)),\quad(0,\{m/2\}),\quad(0,[m/2,m)),\quad(1,\{0\}).
\]

For \(V\) fixed up to \(A\), its output word is fixed in either half. The listed ranges prove order within such a block. Between different \(V\) blocks or between the two halves, the output word strictly separates the blocks. This proves full numerical order.

The same arithmetic proves an AND latch. A compact input \(X=2m+2w+v\) with \(v=0,1\) expands to \(V=X,B=s_0\). The leading right step changes these to \(V=m+2w,B=v s_0\). Its tail is immaterial to the final carry computation. The following \(p-1\) copies of \(F\) return \(X=2m+2w+v s_0\), as follows by dividing the potential \(m(V+B)+(1-B)T\) by \(m\). In particular the first ordinary right step sees the entire work value \(2w\) in its word and clears the carry because that word is even.

## The scratch history

Let \(Q(t)\) be any cubic clock polynomial and \(R_i(t)\) any affine clock forms for \(1\le i\le p-1\). The top bit \(h\) is excluded from the \(V_i\) sum. At **both** phases write the most significant scratch bit as

\[
q_0(t,x)=Q(t)+(1+h)\sum_{i=1}^{p-1}R_i(t)(1+V_i).
\]

The second scratch bit is \((1+h)(1+B)(T\bmod2)\). The remaining \(q-2\) scratch bits are the old **most significant** \(q-2\) scratch bits, moved two positions lower and multiplied by \((1+h)(1+B)\). The same scratch expressions apply at every phase, so their degree is at most three. The lowest old scratch bits are dropped.

To verify full order in the left phase, fix an output work value from the unsaturated half. It determines \(X,s_0\), so the new scratch is constant in its first two bits and monotone in the remaining old scratch suffix by prefix projection. For the saturated work output all states with \(h=1\) have scratch \((Q,0,\ldots,0)\). Any input from the unsaturated half with the same work output has \(X=N/2-1,s_0=1\). Its lower \(V_i\) are all one and \(B=1\), giving that same scratch.

For the low half of the right phase, the upper word \(V'=\lfloor V/2\rfloor\) determines all the \(V_i\) in the sum, so equal output work gives equal most significant scratch. With \(B=0\), the next scratch bit distinguishes the two consecutive tail inputs sharing the right-shifted tail. Within either such input the remaining scratch is monotone because it keeps an old leading prefix. With \(B=1\), all suffix rails below \(q_0\) are zero. The only intersection with a \(B=0\) range in the same output word is the earlier \((A,B)=(0,1)\) at the bottom of the later \((1,0)\) range. Its zero suffix precedes every other encoding there. In the high half the entire scratch is constant, and the output work separates the two halves. These cases cover all equal-work output fibres, where lower-bit order is required.

At the first ordinary right step, \(V=m+2w\). Hence the new highest scratch can equal any prescribed challenge test \(Q_{\rm trace}(t)+\sum_i R_i(t)(w_i+z_i(t))\), where \(w_i\) are work bits and \(z_i\) are the addressed candidate's affine bits. The extra clock terms are absorbed into \(Q\). After that step \(h=B=0\), and each later right step adds two new leading scratch bits and keeps the old leading prefix. The sample is therefore at scratch index \(2(p-2)\) at the next compact boundary, irrespective of the subsequent scratch writes. These extra bits increase physical width only by \(2^{O(p)}\). [Lean shift law](CubicClockHistory.lean)

## Why the direct execute variant needs a different phase interface

Keep the same left letter at two clock settings and put the two right letters on the other side of that affine two-bit clock face. Joint degree three forces the XOR of the two right-letter work outputs to be affine in raw state. This follows by taking the two clock differences, which remove two variables from every surviving monomial.

The AND right letter above ignores \(A\) in its upper output word \(V'\) throughout the raw chain. If an affine companion makes \(V'\) depend on \(A\), its derivative vector in \(A\) is a nonzero constant. Fix \(B,T\) and all scratch bits and enumerate the \(2m\) inputs \(V\) in the low half. Every even and odd pair differs by that same nonzero output mask. By order the highest set bit of the mask is zero on every even output and one on every odd output. The outputs from different pairs also cannot coincide, since the adjacent odd and even labels differ. Thus the upper projection has at least \(2m\) different values before the first input in the upper half. If the companion maps any upper-half input to \(V'\le2m-2\), this is impossible by order. In particular, routing the latch flag back into \(V'\) on the ordinary compact codes cannot be achieved by this affine switch. [Lean capacity lemma](CubicClockHistory.lean)

The history registers make early work comparisons survive the carry phase. A full target-dependent move still needs an ordered way to use a lower retained rail and a compatible final transfer between compact codes.

## A full execute cube cannot be padded by the unchanged fresh-bit interface

The [stateful latch](cubic-stateful-latch.md) has a mode \(\mu\) with compact update
\[
(w,v)\longmapsto 2w+\mu+vb
\]
in the encoded residual, with \(b\) its entering scratch bit. For \(\mu=1\) the first packet sends an even residual to the next odd residual, independently of \(b\). Any later \(b=1\) advances that odd residual to the next work value. All \(\mu=1\) packets are pointwise nondecreasing in time on the compact residual. Hence an execute/reset run required to keep the rejected work value for every candidate must have fresh scratch zero at every macro boundary except the last. The last write has yet to be consumed.

Suppose the validation and execute macro boundaries occupy parallel binary cubes with the same candidate and challenge coordinates free, with at least four challenge coordinates. Suppose the scratch is state-independent, jointly cubic in the clock, and its validation restriction has a nonzero cubic coefficient in those free bits. That coefficient is invariant under changing the fixed phase bits. Its execute restriction is thus a nonzero polynomial of degree at most three. On a cube with \(a\) candidate and \(r\) challenge bits its support has size at least \(2^{a+r-3}\). The required zeros would leave at most \(2^a\) ones, one last write per candidate. This is impossible for \(r\ge4\).

The obstruction concerns padding the short execution tail of the single-candidate construction by a full parallel cube, while using the same fresh cubic interface. It allows arbitrary lower-degree clock corrections. A clock geometry with different free directions, different execute instructions, or state-dependent feeding of the scratch is outside that claim.

Lean verifies the scratch shift identity, the separation of the two tail inputs, and the constant-XOR capacity bound. The Boolean degree and full-chain order arguments are given in the text. [Axiom audit](cubic-clock-history-audit.log)
