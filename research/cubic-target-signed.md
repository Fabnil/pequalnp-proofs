# Address-selected signed moves at joint degree three

The dense signed carry packet admits a comparison with a clock-supplied binary target. A block changes its logical work \(u\) to \(u+(-1)^\sigma\delta\), where \(\sigma\) is its alternating sign. With one block of delay, its clock can supply an enable bit \(Q\) and tests \(G_j(t,u)\) of degree at most two, giving
\[
\delta=Q\land\bigwedge_j [G_j(t,u)=0].
\]
Here \(t\) is the writing block's address, \(Q\) is a pure clock polynomial of degree at most three, and \(u\) is the work at that block's exit. Taking one test for each differing bit gives an exact equality guard. The joint degree bound includes the clock, raw state and test parameters. Every letter preserves numerical order on the full raw chain. Work width stays polynomial in the logical width, and each block has \(O(\log m_{\mathrm{logical}})\) letters when there are \(O(\log m_{\mathrm{logical}})\) tests.

## Shift and pad layout

Let \(D\ge2\) be a power of two and take the left and right phase length \(P=8D\). Put
\[
k=2D-1,\quad e=6D-1,\quad m=2^k,\quad M=m2^e,\quad K=m-2^D.
\]
The work frame is \(X=2mV+mB+T\), \(0\le T<m\), in a range of \(8mM\) elements. Append \(q=e+2\) scratch bits with most significant rail \(y_0\). The left work letter is \(\min(2X+y_0,8mM-1)\). Below saturation its scratch drops the consumed rail and shifts the remainder up. On saturation its first \(q-1\) scratch bits are ones. The bottom scratch bit is the same pure clock expression \(1+\sigma+Q\) in both phases. Unsaturated work output fixes \(X,y_0\) on each fibre, so the scratch suffix projection is ordered. At the saturation boundary the saturated scratch prefix is maximal and the bottom clock bit agrees.

Use the [four-mode right family](cubic-band-bridge.md) with bits \((\widehat\sigma,\widehat\rho)=(\sigma+\rho,\rho)\), where \(\rho(s)\) is the bit of weight \(D\) in the local slot \(s\in[0,P)\). Its lower-tail gate is active exactly when \(B=\sigma\). The first right slot on a live input uses the high branch \(V'=V-M\). The ordinary slots \(1,\ldots,P-2\) use \(V'=\lfloor V/2\rfloor\). The last right slot begins the next sign's normalization, as in the [alternating codes](dense-cubic-bidirectional-arithmetic.md).

The first left letter of the consuming block reads rail zero and completes the prior normalization. The next \(P-1\) letters append the \(e\) pad rails and then the guard rail, followed by the rest of the tail. Pad rails are appended from highest to lowest significance. Thus rail \(i\), \(1\le i\le e\), of the writing block's scratch is read at ordinary right slot \(s=e+1-i\) of the consuming block. With \(\sigma\) the writing block's sign the base pad for rail \(i\) is
\[
y_i^{\mathrm{base}}=\sigma+\rho(e+1-i).
\]
The consuming sign is \(\sigma_{\mathrm{next}}=1+\sigma\), so the base pad there is \(1+\sigma_{\mathrm{next}}+\rho(s)\). The right scratch rows are as follows.

* Rail zero is \(\sigma\). Rail one is \(1+B\). On the active branch \(B=\sigma\) this agrees with its base pad since \(\rho(e)=1\).
* Rails \(2,\ldots,2D\) copy all of \(T\) in high-to-low order on the inactive branch \(B\ne\sigma\). On the active branch they retain their base pads.
* Rails \(3D+1,\ldots,3D+r\), with \(r\le D\), XOR one test each into their base pads. The test reads clock bits and the low bits of \(\lfloor T/2\rfloor\). Every such rail is consumed at a slot between \(2D\) and \(3D-1\), where \(\rho=0\).
* Other pad rows use base constants. The bottom row is \(1+\sigma+Q\).

The right work rows are ordered by the four carry modes. The only equal-work overlap between distinct \(AB\) blocks is from \(01\) to \(10\). Rail one strictly separates the overlap, taking zero in \(01\) and one in \(10\). Equal work within an active \(AB\) block fixes \(T\mathbin{\gg}1\), so all scratch rows agree. Within an inactive plateau, the full copy of \(T\) precedes the tests. Distinct \(T\)'s are therefore ordered independently of the test outputs, and equal \(T\)'s give equal scratch. This covers all old scratch values. The shadow switch and the tests are jointly quadratic before multiplying by the phase bit. The common bottom cubic needs no phase multiplication.

## Exact update

At the preliminary slot the upper word is sent to \(M+2^ew+P_{\mathrm{pad}}\), where \(w\) is the compact residual and \(P_{\mathrm{pad}}\) is the pad integer. On the consuming block the effective carry is \(c=B+\sigma_{\mathrm{next}}\). At mode \(\rho\) with input digit \(A\) it becomes
\[
c'=\rho+(A+\sigma_{\mathrm{next}}+\rho)(c+\rho).
\]
A base pad leaves \(c\) unchanged. An inverted pad resets it to \(\rho\). The preliminary slot has \(\rho(0)=0\) and reads the same \(A\) as ordinary slot one. That pad is untested and \(\rho(1)=0\), so both slots preserve \(c\). Carry initially represents \(Q\). Every failing test is read at \(\rho=0\), so after all \(e\) pad slots the effective carry is exactly \(\delta\). The word is then \(V=m+w\). The tail can be arbitrary.

The next \(D\) ordinary slots, numbered \(6D,\ldots,7D-1\), have \(\rho=0\). They read the low \(D\) bits of \(w\), giving ordinary signed addition or subtraction of \(\delta\). At carry zero the tail shifts. While the carry stays pending, all earlier emitted bits of this work scan equal the sign bit. Assigning that sign fill below the new emitted bit therefore preserves them. At each step the highest tail prefix formed since the work scan began is the reverse chronological list of emitted bits. After \(k\) work slots that list fills the tail, so the tail from the pad stage has no influence there.

Use \(w=2u+1\) for positive and \(w=K+2u\) for negative. The margin conditions are \(2u+1+\delta<2^D\) for positive and \(\delta\le 2u<2^D\) for negative. These clear the carry or borrow before the high \(D-1\) work bits at slots \(7D,\ldots,8D-2\). Those high bits are all \(\sigma_{\mathrm{next}}\), and \(\rho=1\) flips them. The prebridge tail is consequently \(K+2u+1+\delta\) for positive and \(2u-\delta\) for negative. At the final right slot \(V=1\) and \(B=\sigma_{\mathrm{next}}\). Its work output is \(m+K/2+u+\delta\) or \(m+u-\delta\), respectively. Rail zero supplies the sign for the next normalization. Since \(K/2\) is divisible by \(2^{D-1}\), the lowest \(D-1\) bits of \(T\mathbin{\gg}1\) at that slot are exactly the updated logical work bits. Thus the tests read precisely the work that would enter the next command. All scratch used at the next command is written at this final slot.

For \(b\) logical work bits choose the least power of two \(D\) with \(D\ge\max(2,b+1,r)\). The work and scratch together have \(16D+1\) bits and each physical block contains \(16D\) letters. The margin holds for legal adjacent moves on \([0,2^b)\). Attempted moves past its endpoints may be disabled with the same guard. The first block may be initialized from its half-code with its first command's pad rows.

Lean proves the pad reset and fold, the two signed digit identities, the marker separation, the active-tail fibre fact and the half-code arithmetic. The whole decoder, joint-degree bound, address indexing and clock assembly are given above. The replay runs the left and right formulas directly across guarded blocks and chains, checking all relevant right work-fibre types at small widths. [Lean source](CubicTargetSigned.lean) · [Axiom audit](cubic-target-signed-audit.log) · [Replay](check-cubic-target-signed.py) · [Replay output](cubic-target-signed-replay.log)
