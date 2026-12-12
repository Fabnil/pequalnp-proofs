# Synchronized resets in ordered quadratic triangular maps

Number bits from 1 at the most significant end. Let each letter on the full \(s\)-bit chain be nondecreasing and jointly quadratic over \(\mathbb F_2\) in the state and binary time. Valid clock indices form an initial interval. The map is triangular if row \(j\) depends only on \(x_1,\ldots,x_j\) and time. Its own-bit derivative \(A_j(x_{<j},t)\) is affine. For fixed higher inputs and time, the row keeps \(x_j\) when \(A_j=1\) and sets a constant in \(x_j\) when \(A_j=0\). A flip would reverse the \(j\)-th outputs on two inputs whose higher outputs agree. Write \(E_j\) for the retention set \(A_j=1\).

## Retention synchronizes an interval of rows

Suppose row \(i\) has nonzero state slope in \(A_i\), with least significant supported state coordinate \(p<i\). Every row \(p<j<i\) is either invariant throughout the word, or keeps \(x_j\) on \(E_i\) and elsewhere resets to an affine function of time and strictly higher input bits. Row \(i\) itself has the latter form.

Fix a valid time. On the upper-prefix slice \(E_i\), the map of the first \(i-1\) output bits is injective. If \(u<v\) on the slice had the same upper image, the input with prefix \(u\) and \(i\)-th bit one and the input with prefix \(v\) and \(i\)-th bit zero would produce a decrease. For each fixed prefix of length \(p-1\), solve \(A_i=1\) for \(x_p\). The remaining \(i-1-p\) bits vary freely. The first \(p\) outputs are fixed by triangularity. The increasing injection sends the \(2^{i-1-p}\) inputs into an output block of exactly that size, so it preserves the lower \(i-1-p\) bits.

The own-bit derivative in any such row \(j\) is thus one on \(E_i\), since this slice does not involve \(x_j\). At each time the only such affine forms are \(1\) and \(A_i\). The choice is independent of time because the state slopes of both forms are fixed. A derivative identically one gives an invariant row by order. Otherwise write the row at \(x_j=0\) as \(x_p L_j+R_j\), with \(L_j\) affine and \(R_j\) independent of \(x_p\). This expression vanishes on \(E_i\), and flipping \(x_p\) gives exactly \(L_j\) off \(E_i\). The same calculation applies to row \(i\). No polynomial identity on invalid times is needed. Lean checks the injection and the block saturation. [Lean](OrderedRetainingBlock.lean) · [Axiom audit](ordered-retaining-block-audit.log)

## A polynomial compiler controlled by one upper bit

Suppose either every derivative is clock-only, or the least significant row \(i\) with a state-dependent derivative has \(p=1\). Then exact suffix trajectories and suffix-safe cuts on safe graphs are uniformly polynomial-time computable with binary horizon. There is no rank promise. Use the explicit decoder coefficients, and measure time in their length and in the state and address bit counts.

A clock-only row \(j\) that keeps its bit at time \(t\) implies the first \(j\) output bits equal their inputs there. The retained-prefix injection holds on the whole ordered prefix set, so it is a nondecreasing bijection and hence identity. In a requested suffix, locate the last reset \(r\) of row \(j\) by an affine interval feasibility search. With no reset the whole prefix stays fixed. Otherwise evaluate its first \(j-1\) bits just before \(r\), then compute their update and the reset of row \(j\) at \(r\). Later letters fix that prefix. There is just one recursive call per row.

When this recursion reaches the lowest stateful row \(i\) with \(p=1\), use the one-bit upper state \(c\). In rows 2 through \(i\) it suffices to process the \(i\) most recent common resets, or all of them if fewer exist. At each reset every non-invariant row reads only higher old data, so after \(i\) resets these rows forget their earlier values, by induction by row. Between resets the tail is fixed. At each retained reset use the actual value of \(c\) just before the step. Recover the final value of \(c\) separately.

Write \(c'=a(t)c+b(t)\) with \(a\) affine and \(b\) quadratic. If the latest time \(r<t\) with \(a(r)=0\) is in the queried suffix, then \(c(t)=b(r)\); otherwise \(c(t)\) is the starting bit. To search for the common resets of rows 2 through \(i\), represent \(c(t)\) by polynomially many pieces. First split on the borrow when computing \(t-1\). When \(a\) is constant, either every previous time is a reset or there are none. Otherwise let \(M\) be the weight of its least supported address bit. On the aligned \(M\)-blocks the signs on block indices \(2u,2u+1\) are opposite. If \(a(t-1)=0\), use \(r=t-1\). Otherwise the latest reset is at the end of the previous zero block, which is one or two blocks earlier if there is such a block in range. Test the two signs on the borrow partitions for these bounded block-index shifts. In each case every candidate address bit is a copied or constant bit of \(t\). Include the initial-value branch when the candidate is before the queried suffix.

Each piece is specified by affine constraints and binary bounds, which can be split into polynomially many binary-prefix cubes. Its \(c(t)\) is a constant or a quadratic \(b\) at the indicated affine address. Hence the reset mark \(A_i(c(t),t)=0\) is a single quadratic test. Substitute affine variables for the piece, then check whether the resulting polynomial has a nonzero evaluation. Binary search finds the most recent reset; repeating at most \(i\) times supplies all the required reset times. The recursion, searches and reset evaluations are polynomial.

For a mixed example take \(c'=c\) and \(z_j'=(c+t_0)z_j\) for every lower row, with \(t_0\) the least significant clock bit. At each fixed \(c,t\) the tail is identity or all zero, making the letter ordered. The compiler also permits different nonconstant reset data in different rows subject to numerical order and the same derivative hypothesis.

## A nonlinear inverse on the retaining slice

For a pivot past the first bit, triangularity and an affine guard do not give an affine inverse on the active image. Use the ordered quadratic map
\[
(a,b,c,d,e)\longmapsto \big(a,(1+a)b,(1+a)c+ab,ac,d\lor e\big).
\]
On the upper three bits the first four outputs are an increasing injection \(\Psi(a,b,c)\), with code \((b,c,0)\) below \(a=0\) and \((0,b,c)\) below \(a=1\). Within each fixed upper input prefix the last output \(d\lor e\) is nondecreasing. Every row is triangular. The lowest row keeps \(e\) on \(d=0\). The least raw preimage of the odd threshold \((\Psi(a,b,c),1)\) is \((a,b,c,0,1)\). In particular, inversion preserves odd valuation there.

No affine function of the four image-prefix bits returns \(b\). On \(a=0\) its coefficients on output rows two and three would have to be one and zero, respectively. On \(a=1\) the coefficient on row three must be one. Thus the affine inverse argument for a fresh high bit does not give a compiler for general triangular retention. [Fresh-high affine inverse](time-varying-fresh-high.md)

The connection to reset cascades is that a triangular row is a two-state component driven by higher rows. Numerical order and quadratic degree impose the extra synchronization proved above. [On Cascades of Reset Automata](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.STACS.2025.20)
