# A cubic borrow companion and its boundary code

The [feedback packet](cubic-feed-history.md) admits a jointly cubic sign choice in its carry arithmetic. There is an explicit decrease on its compact input code. The output uses an adjacent carry band, so this is a one-step companion and leaves a boundary transfer to be supplied.

Use the same frame \(X=2mV+mB+T\), \(M=m2^e\), \(A=V\bmod2\). Write \(\sigma=0\) for addition and \(\sigma=1\) for subtraction. The work update in the right phase keeps the same upper rows for both signs, \(V'=\lfloor V/2\rfloor\) in the low half and \(V'=V-M\) in the high half.

In subtraction use

\[
B'=A\lor B,\qquad
T'=(m/2)((1+A+B)\bmod 2)+(1-B)(m/2-1)+B\lfloor T/2\rfloor.
\]

The displayed parity is over bits. These are the reflected ordinary right carry rows with the constant high word offset removed. Hence low-half order follows by reflection. For fixed \(V\) in the high half, the two choices of \(B\) are still in ordered ranges. Varying \(V\) gives a strict separation in the output word there. As in the positive packet, the two input halves have disjoint output-word ranges.

The work differences between addition and subtraction are affine. For the carry it is \(A+B\), for the highest tail bit it is one, and in the remaining rows it is \(1+B+x_{i+1}\) at tail position \(i\). Thus a selector of the form \(s\sigma\) for these corrections has degree at most three, where \(s\) is the left/right bit. This sign change does not require the cubic obstruction associated with adding a third exact shift signature.

The high scratch comparison can choose either polarity via addition of \(\sigma\). For every remaining scratch row which uses a tail delimiter or an old prefix bit \(v\), use

\[
(1+B+\sigma)v+(B+\sigma)\sigma .
\]

It copies \(v\) when \(B=\sigma\), and sets the row to \(\sigma\) otherwise. For subtraction the work's only \(A,B\)-overlap is between the earlier \(01\) block and the later \(10\) plateau. The latter has ones in all these suffix rows, so the same delimiter and prefix proof of order works. The common lowest scratch row may be \(Q+\sigma\), with \(Q\) a pure cubic clock polynomial. The sign-dependent scratch rows are at most quadratic before local phase selection.

For subtraction the effective borrow is \(1-B\), and the corresponding division potential is

\[
m(V-(1-B))+
\begin{cases}
T & B=1,\\
m-1 & B=0 .
\end{cases}
\]

Under the ordinary subtraction right letter it divides by two with floor. One way to see this is to subtract the reflected positive potential from \(4mM-1\). The reflected right letter contributes a constant \(2mM\), which the omitted high upper-word offset cancels.

Starting on \(X=2m+w\) with \(w\ge1\) and all earlier append rails zero, supply an entering physical \(B=0\) at rail \(e\). The leading right letter leaves \(V=M+2^e w\), keeps the borrow, and sets tail \(m-1\). After \(k+e\) ordinary right letters \(V=1\) and the division potential equals \(m+w-1\). The borrow has cleared, so the resulting raw work is \(3m+w-1\). This is an exact decrease of the represented work by one with respect to the new band. Starting this same subtraction block again at \(3m+w-1\) would leave its first right step's output above the high-half threshold. The next right step would use the preliminary translation again.

Thus the low carry row, the ordered scratch discriminator, and the sign bit all admit a common cubic scheduler. The unresolved step for a repeatable two-direction compiler is the transition between the adjacent compact bands with a compatible choice of work signatures.
