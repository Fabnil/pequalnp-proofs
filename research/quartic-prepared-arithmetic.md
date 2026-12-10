# Joint degree four for prepared upward arithmetic

A fixed register of \(2p+2\) physical bits can prepare its own carry and execute an upward step at joint degree four, including the mode and direction bits. Here \(p\ge4\) is a power of two. An additional direction restores the match marker while preserving work. This refines the [quartic upward arithmetic](quartic-upward-arithmetic.md), which takes a prepared scratch carry as input.

Write an entering state as \(x=8w+4v+s\), with \(v,s\in\{0,1\}\) and \(4w+4<2^{p-1}\). The slot at bit index one, denoted \(b\), starts at zero. Given the commit bit \(u\) and direction bit \(\beta\), a round implements
\[
 x\longmapsto 8\bigl(w+u(1-\beta)v\bigr)+4\bigl((1-u)v+u\beta\bigr).
\]
A round with \(u=0\) preserves work and marker. A real commit advances the work exactly for a matched marker \(v=1\), then leaves marker zero. The other commit preserves work and restores marker one. Both commits are idempotent and return the disposable slot to zero.

## Preparation letters

In the [four-stage upward word](quartic-upward-arithmetic.md) replace both copies of \(L\) by \(L'\) and both copies of \(R\) by \(R'\). The schedule is
\[
 (L',P_0),\quad(C_+,R'),\quad(P_0,L'),\quad(R',C_+),
\]
each pair repeated \(p\) times. The carry and copy planes stay fixed.

Below saturation \(L'\) replaces the old scratch by \(x_2+\beta\) and shifts left, with bottom output zero. On saturation every output is one. Output bit one is \(h\lor(x_2+\beta)\), where \(h\) is the raw top bit and the inner sum is in \(\mathbb F_2\). The other output rows have the original degree-two formulas of \(L\). Below saturation the output above bit one strictly increases with the prefix \(x\mathbin{\gg}1\). The two raw states with that prefix have the same replacement bit. This proves numerical order on the full chain.

The map \(R'\) retains the upper rows of a right shift, clears scratch and sets the disposable output bit to \(u(x_3+\beta)\). Its lower two output bits depend only on the retained prefix \(x\mathbin{\gg}3\), so it is also globally ordered and jointly quadratic. The same two affine phase controls as in the upward word select \(L',P_0,C_+,R'\). This gives the total bound four. [Lean order, shift and level identities](QuarticPreparedArithmetic.lean) · [Audit](quartic-prepared-arithmetic-audit.log)

## Exact effect of the round

Use the zero-hole notation \(E_j\) from the upward word. The first phase shifts through \(E_{p-1}\), with the hole fixed. Rewriting bit one of \(L'\) inserts a scratch bit during each shift. The first inserted bit is \(e_1=v+\beta\), and the second is \(e_2=\beta\), because the original \(b\) was zero. The former arrives at position \(p+1\) and the latter at position \(p\). All subsequent insertions lie below the hole in position \(p-1\).

The second phase starts with high integer \(8w+4v+e_1\) above the carry plane and carry \(e_2\). The \(C_+,R\) digit recurrence adds this carry. Any initial tail below the plane is shifted out. Edits to the bottom two rows by \(R'\) cannot enter a higher row during this phase, since the carry cell reads only its higher plane and the right shift moves the lower edits down. Addition of \(e_1+e_2\le2\) leaves the data above the two low bits intact. The last \(R'\) therefore stores \(b=u(v+\beta)\) and clears scratch while preserving \(w,v\).

The third phase shifts through \(E_p\). The first \(L'\) inserts \(v+\beta\) as the initial carry, and subsequent insertions land lower. After the first right shift of the final phase the bit at position \(p-1\) is zero, since it came from the hole. While carry one persists the emitted sum bits are zero and the following right shift restores that zero at the bottom of the carry plane. Clearing the lower tail in this case erases only processed zero sum bits and filler. Once carry is zero the tail is preserved. Thus the digit recurrence emits the bits of \(4w+2v+b+(v+\beta\bmod 2)\). Again, the bottom two edits by \(R'\) cannot enter a higher row during the right shifts. The sum fits in \(p-1\) bits, so after these bits have been emitted the final carry cell fixes the result. The last \(R'\) sets \(b'=u(v_{\rm out}+\beta)=0\) and scratch zero, giving the stated output.

The entering zero at slot \(b\) is necessary for this argument. At \(p=4\), \((w,v,b,s,u,\beta)=(0,1,1,0,0,0)\) makes the second phase return 8 instead of 4, since the second inserted carry reaches the marker. The round preserves the zero-slot promise on its specified domain.

The arithmetic requires no extra mode selector. The separate remaining problem is to update the match marker from a trace check and keep the same quartic coefficient bound. Lean checks primitive order and the numerical level relations. The zero-hole schedule and the carry assembly are written arguments.

