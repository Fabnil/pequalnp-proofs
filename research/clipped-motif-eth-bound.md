# A clipped clock makes two-slot motif avoidance costly

Consider the following parameter search. The input gives a binary interval \(I\) inside a Boolean clock cube, a profile \(L(u)\) of \(d\) affine clock bits, one joint quadratic bit \(Q(a,u)\) in a parameter \(a\) and clock \(u\), and a list of forbidden adjacent pairs of labels \((L(u),Q(a,u))\). Decide whether some \(a\) avoids the forbidden pairs for all consecutive slots inside \(I\).

Assuming ETH, there is no uniform \(N^{o(d)}\)-time algorithm for this problem on inputs of length \(N\) with \(d=\Theta(\log N)\). In particular a polynomial-time algorithm would contradict ETH. The interval is a fixed terminal suffix of the full cube, independent of the unknown parameter, and the clock polynomial is affine in \(u\) after fixing \(a\). The forbidden pairs can be listed explicitly. This concerns parameterized motif avoidance, without the additional packet-map constraints for rank-three trajectories.

## A selector in each dyadic piece of a fixed suffix

Take \(g\) groups, each with a positive number \(h_b\) of choices. For group \(b\), use parameter bits
\[
\chi_{b,0}=0,\qquad \chi_{b,1},\ldots,\chi_{b,h_b-1},\qquad \chi_{b,h_b}=1.
\]
The two endpoint values are substitutions. Write the binary clock coordinates in increasing significance. For each group place \(2h_b+1\) new coordinates after the coordinates of earlier groups. For choice index \(j=1,\ldots,h_b\), give its first coordinate the coefficient \(\chi_{b,j}+\chi_{b,j-1}\) and its next coordinate coefficient zero. Call that latter index \(i_{b,j}\) a guard coordinate. Finally give the group's boundary coordinate \(p_b\), just above all its guard coordinates, coefficient one. Define
\[
Q(a,u)=\sum_i c_i(a)u_i
\]
with these coefficients. Arithmetic in the clock and parameter formulas is in \(\mathbb F_2\).

Let \(A\) be the binary address with zeros exactly at the boundary indices \(p_b\) and ones everywhere else. Use the terminal interval \(I=[A+1,2^q-1]\), where \(q\) is the total number of clock bits. Binary comparison with \(A\) partitions \(I\) into \(g\) full dyadic cubes: cube \(b\) has coordinates above \(p_b\) fixed to those of \(A\), coordinate \(p_b=1\), and all lower coordinates free. The largest boundary index with a one therefore identifies the cube exactly. Include the \(g\) boundary bits in the affine profile.

Add a profile field of \(\lceil\log_2(g+1)\rceil\) bits. Define a vector code \(\mu_i\) equal to the nonzero binary identifier of group \(b\) when \(i=i_{b,j}\) is one of its guard indices, and zero otherwise. The field uses coefficient \(\mu_i+\mu_{i-1}\) for coordinate \(u_i\), with \(\mu_{-1}=0\). Consequently its difference for consecutive slots across carry \(i\) is exactly \(\mu_i\).

The forbidden two-slot pattern is defined as follows. Its two boundary fields must identify the same cube \(b\). Its two added profile fields must have difference \(\mu_i\) equal to the identifier of that same \(b\). Its two clock bits must be
\[
(K_b,K_b+1),\qquad K_b=1+(g-b)\pmod 2.
\]
The rule depends only on the two labels, and enumerating all possible label pairs gives an explicit motif list. A boundary crossing between two pieces fails the same-cube test. A carry at a nonguard coordinate or a guard belonging to another group fails the difference test.

Consider an internal carry at \(i_{b,j}\) in cube \(b\). In the earlier slot, all bits below the carry coordinate are one, its guard bit is zero, and the bits above it and below \(p_b\) are freely chosen. Each earlier complete group contributes zero to the coefficient sum, since the differences telescope to \(\chi_{h,h_h}=1\) and its boundary coefficient adds one. The prefix in the current group telescopes to \(\chi_{b,j}\), so the carry changes \(Q\) by \(\chi_{b,j}\). The fixed high coordinates contribute \(K_b\): the current boundary contributes one, and every later group contributes one from its nonboundary coordinates, all fixed to one, and zero from its boundary. Thus the first bit of the pair equals
\[
K_b+\chi_{b,j}+\sum_{i_{b,j}<i<p_b}c_i(a)u_i .
\]
If \(\chi_{b,j}=0\) the pair cannot be forbidden. If \(\chi_{b,j}=1\) a forbidden pair occurs exactly when some later coefficient in this cube is nonzero, since the remaining high bits inside the cube are free. All such coefficients are zero exactly when \(\chi_{b,j'}=1\) for every \(j'>j\). It follows that avoidance within \(I\) is equivalent to
\[
0=\chi_{b,0}\le\chi_{b,1}\le\cdots\le\chi_{b,h_b}=1
\quad\text{for every }b.
\]
In the usual Boolean order this selects exactly one index in each group, certified by its only nonzero increment \(\chi_{b,j}+\chi_{b,j-1}\).

## Reduction from sparse 3-SAT

Partition the \(m\) clauses of a sparse 3-CNF into \(g=\lceil\sqrt m\rceil\) chunks of at most \(\lceil m/g\rceil\) clauses. For each chunk list its satisfying assignments to its at most \(3\lceil m/g\rceil\) occurring variables. An empty list certifies unsatisfiability immediately. Otherwise pad the list by repeating entries to the same size
\[
h_b=T=2^{3\lceil m/g\rceil+g}
\quad\text{for every }b .
\]
Consequently the interval, profile and forbidden motif rule can be fixed from \(m\) independently of the input formula.

For every variable \(x\) in chunk \(b\), its chosen assignment bit is the affine expression
\[
y_{b,x}=\sum_j(\chi_{b,j}+\chi_{b,j-1})\,\mathrm{choice}_{b,j}(x).
\]
Impose affine equality of these bits in all chunks sharing a variable. Use Gaussian elimination to substitute an affine parametrization of the solution set for the \(\chi\) bits. If the affine equations are inconsistent, return a fixed negative instance. This makes the avoidance problem unconstrained in its new parameter \(a\), with the same joint quadratic degree for \(Q(a,u)\). The formula is satisfiable exactly when some parameter selects one mutually consistent local assignment in every chunk, which by the first part is exactly motif avoidance.

The fully explicit data include the \(q=g(2T+1)\) clock positions, the profile coefficient matrix, all coefficients of the bilinear clock decoder after affine substitution, the \(q\)-bit clipping endpoints, and the two-slot motif list over at most \(2^{d+1}\) labels. The total output length and construction time are \(2^{O(\sqrt m)}\), while the explicit clock dimension ensures \(\log N=\Omega(\sqrt m)\). The profile has \(d=g+\lceil\log_2(g+1)\rceil=\Theta(\sqrt m)\) bits. An \(N^{o(d)}\)-time algorithm would therefore solve sparse 3-SAT in time \(2^{o(m)}\). The [sparsification lemma](https://cseweb.ucsd.edu/~russell/ipz.pdf) gives the claimed ETH consequence.

The proof is textual. The contrast with [full-block avoidance](parametric-long-motif-avoidance.md) is that clipping creates several distinct dyadic fragments, each implementing its own choice. Affine consistency can couple the choices across fragments.
