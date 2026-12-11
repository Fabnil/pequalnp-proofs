# A dense cubic decoder for affine-addressed adjacent moves in both directions

There is one polynomial-width ordered decoder of joint degree three implementing an adjacent move at an affine-addressed edge. A supplied affine bit enables the move and another affine bit chooses its direction. Both endpoints and all intermediate logical states use the signed packet's legal range. An edge with lower endpoint \(t\) supports the moves \(t\mapsto t+1\) and \(t+1\mapsto t\) while fixing every other logical state. The same increasing encoding works for every edge and direction.

The decoder uses the [alternating signed packets](dense-cubic-bidirectional-arithmetic.md) with one fixed linear tap of work bits. Its phase schedule encodes the displacement as the number of falling edges of a binary-addressed affine bit.

## The paired maps and the seam

Take \(M=2^b\) logical states with \(b\ge1\). Set \(B=16M=2^{b+4}\) and use the fixed tap \(f(u)=u_0+u_1+u_{b+4}\) over \(\mathbb F_2\). Throughout the work interval of interest there is one boundary where \(u_{b+4}\) changes, at \(u=B\). In the relative coordinate \(x=u-B\), the colours on the negative side are \(0,1,1,0\) in each cycle of four, and on the nonnegative side are their complements. Every monochromatic run has length two except the colour-zero singleton at \(x=-1\) and colour-one singleton at \(x=0\).

Group work steps with minus first and plus second. For a pair \((a,b)\), apply minus if the current colour is \(a\) and then plus if the resulting colour is \(b\). Denote the four pairs \((0,0),(0,1),(1,0),(1,1)\) by the digits \(0,1,2,3\), in chronological words. Write \(C_a=(a,a)\) and \(T_a=(a,1+a)\). The pair \(C_a\) moves a point one left exactly when it is at the start of a run of colour \(a\). The pair \(T_a\) moves a point of colour \(a\) one left within its run, stopping at its start, or moves a point of the opposite colour one right.

Use the run starts

\[
e_0(j)=
\begin{cases}4j-1&j\le0,\\4j-3&j>0,\end{cases}
\qquad
e_1(j)=e_0(j)+\begin{cases}1&j=0,\\2&j\ne0.\end{cases}
\]

Here \(e_1(j)\) is the start of the colour-one run following \(e_0(j)\). Embed logical address \(i\in[0,M-1]\) at \(x=e_0(i-(M-1))\). Its absolute logical work index in the signed packet is \(u=12M+4i+3\), with fixed leading and trailing bits.

## The displacement from a binary clock

The right-shift words for a value \(q\in\{0,1\}\) are \(R(0)=1111\) and \(R(1)=2222\). In right-shift mode the metadata \(v\in\{0,1\}\) is represented at \(e_v(j)\). Four \(T_q\) pairs move the representative to \(e_q(j+[v=1,q=0])\). In particular, on each falling edge of the supplied \(q\) the run ordinal increases by one. For left-shift mode the metadata \(v\) is at \(e_v(j-v)\), so metadata one is the preceding colour-one start. The words \(L(0)=3311\) and \(L(1)=0022\) take this to \(e_q(j-[v=1,q=0]-q)\). The two initial \(C_{1-q}\) pairs perform the crossing at most once. The \(T_q\) pairs find the start of the resulting run. These four identities apply also at the two singleton runs.

Let a displacement \(D\in[0,M-1]\) be given by \(b\) affine bits. The clock scans a raw \(b+1\)-bit field \(r=(r_b,\ldots,r_0)\) in numerical order. For \(0\le i<b\), set \(p_i\) equal to the bit of \(D\) at position \(b-1-i\), and set \(p_b=p_{-1}=0\). Supply

\[
q(r)=\sum_{i=0}^b (p_i+p_{i-1})r_i
\]

over \(\mathbb F_2\). This is degree two even with the varying displacement bits. If the successor of \(r\) flips bits \(0,\ldots,i\), the two values of \(q\) differ by \(p_i\). There are \(2^{b-i}\) such successor steps for each \(i\). Hence \(q\) changes exactly \(2D\) times and starts and ends at zero. There are precisely \(D\) falling edges. An \(R\) scan starting at \(e_0(j)\) therefore ends at \(e_0(j+D)\), and an \(L\) scan ends at \(e_0(j-D)\).

## A complete dense control table

A command has two phase bits \(x,y\) in numerical order, then the \(b+1\) rotation bits \(r\), then two pair-slot bits and a last bit for the writer's sign. There are four pairs per \(r\). The phase \(00\) uses \(R(q)\), and \(10\) uses \(L(q)\). Every phase occupies the full binary cube of its lower fields.

For the static part of the controls use this table, where \(\epsilon=0\) selects up and \(\epsilon=1\) down, and \(\delta=1\) enables the gate.

| \(\epsilon,\delta\) | \(00\) | \(01\) | \(10\) | \(11\) |
| --- | --- | --- | --- | --- |
| \(0,0\) | \(1111\) | \(0113\) | \(3311\) | \(0131\) |
| \(1,0\) | \(1111\) | \(2331\) | \(3311\) | \(2313\) |
| \(0,1\) | \(1111\) | \(3213\) | \(3311\) | \(3231\) |
| \(1,1\) | \(1111\) | \(1031\) | \(3311\) | \(1013\) |

In phases \(01\) and \(11\) these are the actual words. On the representatives \(e_0(j)\) every phase-\(11\) word is identity. The phase-\(01\) words act respectively as identity, identity, the seam move \(e_0(0)\mapsto e_0(1)\), or its reverse. Each seam move fixes every other representative. They are idempotent, so their repetition over all \(r\) gives exactly the desired action. The identities hold on the whole two-sided chain, by the certified finite table and translation by multiples of four away from the seam.

The static table outputs one selector bit \(a\) or \(b\) according to the writer's sign slot. It has seven arguments: the two phase bits, direction, enable, the two pair-slot bits and the writer sign slot. Its Boolean Möbius coefficients of degree greater than three vanish, as checked in Lean. Add \((1+y)q(r)\) to both selectors. This complements every letter in \(1111\) and \(3311\) when \(q=1\), giving \(R(q)\) and \(L(q)\), and preserves the joint-degree-three bound. Substituting affine expressions for direction, enable, and displacement bits also preserves the degree.

For a target edge with lower address \(t\), take \(D=M-1-t\); its binary bits are the complements of the bits of \(t\). After the \(R\) phase, logical \(i\) is at \(e_0(i-t)\). The seam phase therefore acts on precisely the required endpoint. The left scan undoes the displacement on the entire image. Use \(0\le t<M-1\) when the gate is enabled, keeping the result within the logical range.

## Raw packet timing and bounds

The signed decoder with tap \(f\) updates by minus or plus when \(f(u)\) equals the requested colour. If the writer's sign bit is \(z\), its next packet has sign \(1+z\). Write \(Q=z+\mathrm{selector}\) in the delayed scratch row. The ensuing guard equals one just at the requested colour in the next sign. Thus the even writer of a pair supplies its minus command and the odd writer supplies its plus command. This realizes the pair operations without substituting a binary predecessor into a cubic polynomial. Physical command boundaries are the normalized layers of the next minus packet. Initialization supplies the first half-code and scratch as for the signed packet. The terminal normalization finishes the last packet.

The displacement field, representatives and pair words keep relative work within \([-4M-7,4M+7]\). For \(M\ge2\) the chosen midpoint \(B\) keeps this interval inside \([0,2B-1]\), with only the indicated colour seam. The signed packet can choose its work bits and two guard bits to fit this range with \(P=O(b)\). Its physical chain has \(2^{O(P)}=M^{O(1)}\) states. Each raw clock block of one edge command has \(4\cdot2^{b+1}\cdot4\cdot2\) writers, a power of two. The physical micro-clock appends the existing \(P\)-letter phase and repetition fields. Numerical order throughout the full physical chain follows from the signed packet, including raw inputs outside the chosen work codes.

Lean checks the right and left translation words, both seam moves and the padding return on every integer ordinal, with the low-degree table certified by kernel reduction. The counting of falling edges, the composition of the scans, and the physical code and address bounds are in the text. The enable and direction here are affine raw clock signals. [Lean](CubicSeamMoves.lean) · [Axiom audit](cubic-seam-moves-audit.log)
