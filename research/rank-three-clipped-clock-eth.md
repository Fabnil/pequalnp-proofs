# Rank-three ordered endpoints with logarithmic profiles are ETH-hard

Assume the Exponential Time Hypothesis. There is no uniform \(N^{o(d)}\)-time algorithm for exact ordered endpoint evaluation with \(d=\Theta(\log N)\) affine clock profile bits and one quadratic clock bit, even if every realized letter has rank at most three. The chain has explicit polynomial width, and all maps are explicit functions of the affine profile and the scalar bit. The same lower bound holds for computing a probe forced in every coherent cut of a safe graph. In particular this excludes polynomial time under ETH in the logarithmic-profile rank-three regime.

Use the [clipped selector construction](clipped-motif-eth-bound.md) and its affine substitution of consistency constraints from sparse 3-SAT. Its clock coefficient groups have a terminal interval \([A+1,2^q-1]\), partitioned into dyadic pieces indexed by \(b=1,\ldots,g\). At a carry \(i_{b,j}\) inside piece \(b\), a bad pair of scalar bits \((K_b,K_b+1)\) detects \(\chi_{b,j}=1\) with a later nonzero coefficient in this piece. Their absence is equivalent to one valid unary choice per group. The construction below realizes the test by rank-three maps and evaluates every substituted parameter value in one binary clock.

## Carry recognition with an ordered threshold

Enlarge each group by \(e\) helper coordinates after its final guard and below its boundary bit, with zero coefficient in \(Q\). Here \(e=1+\lceil\log_2(g+2)\rceil\). The boundary positions, clock length and address \(A\) are updated accordingly, so \(A\) has ones at the helper positions. These changes do not affect the selector or its basis of fixed high contributions \(K_b=1+(g-b)\).

Use an \(e\)-bit affine field \(C(u)\). Assign a carry code \(\mu_i\) to each clock-bit index \(i\). For guard carries of group \(b\), use a distinct nonzero identifier \(\gamma_b\) in the tag-zero half of this code space. At the *first* boundary \(p_1\) use a distinct tag-zero code \(\rho\), reserved solely for reset. Use tag-one codes everywhere else. On the \(e\) consecutive helpers of each group, choose successive tag-one code values starting at the tag vector and cumulatively adding the \(e-1\) other coordinate vectors. The coefficient of \(u_i\) in \(C(u)\) is \(\mu_i+\mu_{i-1}\), with \(\mu_{-1}=0\). Thus its difference across carry \(i\) is precisely \(\mu_i\). The first helper follows a guard and therefore has a tag-one coefficient. The remaining helper coefficients are the \(e-1\) untagged coordinate vectors. Together they span the entire \(C\)-field.

Let \(M\) be the maximum numerical code of this field, and choose its affine offset so that \(C(A)=M\). Ask for predecessor code \(M\) in addition to the old bad-pair test. Within piece \(b\), for every guard carry the helper coordinates are free higher coordinates. They can make the predecessor code \(M\) independently of all nonzero coefficients of \(Q\). Consequently an internally forbidden adjacent pair exists exactly when one exists with labels
\[
(C_{\rm old},Q_{\rm old})=(M,K_b),\qquad
(C_{\rm new},Q_{\rm new})=(M\mathbin{\oplus}\gamma_b,K_b+1).
\tag{1}
\]
Carry codes distinguish this situation from other guards and from the special reset. Include the \(g\) boundary bits in the affine profile; let the current piece index be the largest set boundary bit's index \(b\), or zero if none is set.

## A three-output physical alphabet

The physical chain consists of three ordered bands. The lower band holds failure codes \(f(C)=\operatorname{num}(C)\), so that \(f(M)\) is the maximum failure code and \(f(0)=0\). The middle band holds live codes \(a_b(C,Q)\). Use disjoint subbands decreasing with \(b\): every code for piece \(b'\) with \(1\le b'<b\) is greater than every code for piece \(b\). Within each subband for \(b>0\), make the particular code \(a_b(M,K_b)\) its unique minimum \(m_b\), and assign all remaining codes in any fixed order. Allocate a subband for label \(b=0\) as well. The greatest state \(W\), above the entire middle band, records a successful parameter already found.

At each scan slot the raw admissible outputs are exactly the current failure code, the current live code and \(W\), or a subset of those three. Its map is given by two possible threshold changes.

- A reset slot has current \(b=1\) and \(C=M\mathbin{\oplus}\rho\). It sends the largest failure code to the current live code. Other failure codes map to current failure; live codes remain live.
- A test slot in piece \(b>0\) has \((C,Q)=(M\mathbin{\oplus}\gamma_b,K_b+1)\). It sends all previous live codes at most \(m_b\) to current failure. Other live codes map to current live; failures remain failures.

At all other slots failure stays failure and live stays live. All maps fix \(W\). Reset and test rules cannot coincide, because their requested current carry codes differ. Each map is nondecreasing: a reset changes only the top of the failure band, and a test changes only a lower initial segment of the live band. Each map has rank at most three. The letter's dependence on the current piece, clock bit and affine field is a finite table.

## Isolate the clipped interval without a clock threshold gate

For a fixed parameter, scan the entire low clock cube. Whenever \(u>0\) and no winner has been reached, the input to slot \(u\) represents its previous label in the failure or live band. At the crossing \(A\to A+1\), the carry is exactly \(p_1\), the current piece is 1, and the previous code equals \(C(A)=M\). Thus a failure resets at this slot, and a live state stays live. A test cannot act at this slot. Any earlier scan history has therefore been erased, except an already found winner.

After that crossing there can be no further reset of a failure. Such a reset would require previous code \(M\) and current code \(M\mathbin{\oplus}\rho\), hence a carry of \(p_1\) by uniqueness of the reset carry code. In the first clipped piece the bit \(p_1\) is already fixed to one; in every later piece the current piece identifier is not 1. This covers every slot of the terminal interval. Earlier reset requests need no restriction because they precede the actual reset at \(A+1\).

If two adjacent slots lie in the same piece \(b\), a live track is killed exactly on a pair in (1), because its preceding live code is at most \(m_b\) exactly when it equals \(a_b(M,K_b)\). When a pair straddles two clipped pieces, the old piece \(b'\) is smaller than the new piece \(b\); the decreasing subband order puts its live code above \(m_b\), so it cannot cause a spurious kill. Thus, following the actual reset, live persists to the end of the scan exactly when the parameter avoids all forbidden pairs of the clipped selector.

## Parameter enumeration, reflexive pass and input size

Put the free affine parameter bits at the top of the binary clock, then one phase bit, then the scan address \(u\). Phase zero scans the full low cube as just described. Phase one repeats a final letter that sends every failure code to zero, every live code to \(W\), and fixes \(W\). It is nondecreasing, idempotent and of rank two. The trajectory from zero ends at \(W\) exactly if some parameter gave a valid clipped selector. Otherwise the final phase leaves zero. The full pass fixes \(W\). Its rank bound is three for every parameter, phase and low address.

Concatenate the pass with its reflected copy, using reflection \(x\mapsto W-x\) and an additional affine phase bit. The start is zero, the taboo is \(W\), and the probe is \(W\) between passes. For a successful instance the first pass reaches the probe and its reflected continuation ends at zero. For an unsuccessful instance the first pass reaches zero, the reflected pass fixes zero, and the hypothetical probe reaches the taboo. The graph is safe in both cases, and every coherent cut returns the quantified answer at the probe.

For the balanced 3-SAT reduction with \(g=\lceil\sqrt m\rceil\), profile dimension is \(d=g+e+O(1)=\Theta(\sqrt m)\), and physical width \(O(g2^e)\) is polynomial in \(g\). The explicit clock and quadratic coefficient matrix and the full rank-three transition table have total length \(N=2^{\Theta(\sqrt m)}\) after identical-selector padding, and are built in \(2^{O(\sqrt m)}\) time. The quadratic scalar bit remains affine in the scan coordinates for a fixed parameter. Every requested probe or endpoint address is given in binary. An algorithm of time \(N^{o(d)}\) would violate ETH via sparse 3-SAT, as in the clipped selector. The reduction is subexponential in the source length, and does not assert NP-hardness under polynomial-time reductions with logarithmic profiles.
