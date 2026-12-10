# A quartic scheduler for an upward arithmetic round

Let \(p\ge4\) be a power of two and use \(W=2p+2\) physical bits. For every \(z<2^{p-2}-1\) and \(e\in\{0,1\}\), the following fixed four-phase word sends \(2z+e\) to \(2(z+e)\). Each phase repeats its two slots \(p\) times. The letters are nondecreasing on the entire physical chain. Their explicit joint degree in state and the three selector bits is at most four.

| Phase | Slot zero | Slot one |
|---|---|---|
| 00 | \(L\) | \(X\) |
| 01 | \(C_+\) | \(R\) |
| 10 | \(P_0\) | \(L\) |
| 11 | \(R\) | \(Y\) |

Here \(L,R,C_+,P_0\) are the existing [shift, carry and copy maps](./joint-degree-pspace-binary.md). Use the plane \((A,B,C)=(x_{p+1},x_p,x_{p-1})\) as before. In the formerly spare slots put \(X=P_0\) and \(Y=C_+\). In particular \(Y\) has plane outputs \((0,1,2,2,2,3,4,4)\) on inputs \(0,\ldots,7\), preserves all higher bits and writes \((1+B)x_h\) in every lower row \(h<p-1\). Its full-order proof is the same as for the carry cell.

## Exact effect for unbounded register width

For a bit index \(j\) let \(E_j(y)=2^{j+1}\lfloor y/2^j\rfloor+(y\bmod2^j)\), the code obtained by inserting a zero at bit \(j\). The first phase maps \(E_{p-1}(y)\) to \(E_{p-1}(2y)\) in each pair of slots. The left shift places the zero at \(B\); \(X\) moves the bit at \(C\) up into that hole, restoring a zero at \(C\) and leaving lower data. Starting from \(x=2z+e<2^{p-1}\), the first phase therefore ends at \(2^{p+1}x=E_p(2^p x)\). The shifts fit below saturation with the prescribed width.

In the next phase, \(C_+\) on an input with \(B=0\) moves \(A\) down to \(B\) and makes \(A=0\), retaining the lower bits. The right shift then restores the hole at \(B\). This sends \(E_p(y)\) to \(E_p(\lfloor y/2\rfloor)\). It follows that the phase ends back at \(x\). In phase 10, \(P_0\) with \(B=0\) moves \(C\) up to \(B\) and clears \(C\). The left shift that follows again restores the hole at \(B\). This sends \(E_p(y)\) to \(E_p(2y)\), so the phase again ends at \(2^{p+1}x\).

After the first \(R\) of phase 11, decompose the state as \(2^{p+1}v+2^p b+t\), with \(t<2^p\). Initially \((v,b,t)=(z,e,0)\). Throughout the phase, \(b=1\) implies \(t=0\). For \(b=0\), the map \(Y\) lowers \(A\) to \(B\), clears \(A\) and preserves the tail. For \(b=1\), the cases \((A,B,C)=(0,1,0),(1,1,0)\) give plane outputs 2 and 4 respectively, with zero tail. In each case the next application of \(R\) yields the recurrence
\[
  v' = \lfloor v/2\rfloor,\qquad b'=(v\bmod2)b,\qquad
  t'=\lfloor t/2\rfloor+2^{p-1}((v\bmod2)\mathbin{\mathrm{xor}}b).
\]
This is ordinary addition of the initial \(e\) to \(z\), emitting the sum bits from low to high. Just before the last \(Y\), after \(p-1\) such recurrences, \(v=b=0\) and \(t=2(z+e)\), since the entire sum fits within \(p-1\) bits. The last \(Y\) is the identity there.

## Joint degree and a remaining compiler step

Each of \(L,R,C_+,P_0\) occurs twice. More explicitly, with phase bits \(s_1,s_0\) and slot \(\ell\), the value of \(s_0\) selects either the pair \((L,P_0)\) or the pair \((C_+,R)\). The value of \(s_1+\ell\) selects the member of that pair. Each selector thus has degree at most two and every primitive has state degree at most two. The joint degree is at most four.

Both directions are unnecessary at the level of abstract logical factors if a fixed decrement can be supplied once per macro. Start every logical letter from codes \(M+i\) with \(M\) a power of two and \(0\le i<m\le M\), apply the fixed ordered clamp \(w\mapsto\max(w-M,0)\) on a \((1+\log_2 M)\)-bit work word, and then send \(i\) to \(M+f(i)\) using upward elementary moves alone. Process \(i=m-1,\ldots,0\) and advance it one step at a time until its target. Every prior higher source has already reached a target no lower than the current one, so no unintended merge occurs. On this work word the clamp has degree at most two: each lower output bit is its corresponding input bit times the top input bit, and the highest output is zero.

The same upward subroutine can also normalize the marker between candidate traces. At work level \(z=2w+b\), use entering scratch \(e=u(b+\beta)\), where \(u=0\) is validation, \(u=1\) is execution, and \(\beta=1\) designates a dummy normalization direction. Validation adds zero. Real execution adds \(b\) and normalizes the marker to zero. Dummy execution adds \(1-b\), fixes the work state, and normalizes the marker to one. Both execution cases are idempotent. Hence repeated dummy rounds restore a matched marker for the next candidate even if the verifier has rejected the current one.

This verifies a quartic arithmetic subroutine and a factorization that needs no downward guarded operation. A full quartic PSPACE compiler still needs a joint-degree-four schedule joining the scratch initialization and verification with this subroutine. The four-phase schedule above has no validation slots. Switching between its arithmetic decoder and another mode generally raises the degree.
