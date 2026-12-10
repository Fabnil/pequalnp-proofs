# Quartic trace validation by comparing consecutive Gray symbols

A constant-width ordered word can check a whole proposed assignment to a NAE-3CNF instance using two quadratic clock taps. Its decoder has joint degree at most four. This is a temporal check and can verify relations unavailable to a pointwise quadratic challenge test. The validation module does not yet give a quartic compiler for arbitrary ordered words: it still needs to be joined to the arithmetic schedule within the degree budget.

## Two ordered letters per symbol

For one distinguished two-bit symbol \(c\), write \(a,b\) for equality to its first and second bits respectively. Use the following ordered maps on the entire eight-state numerical chain, listed in input order from zero to seven:
\[
\begin{array}{c|rrrrrrrr}
 E_0&0&0&0&0&0&2&5&7\\
 E_1&1&3&4&6&7&7&7&7\\
 G_0&0&0&0&0&0&1&6&7\\
 G_1&0&1&6&7&7&7&7&7
\end{array}
\]
Apply \(E_a\) then \(G_b\). On the three canonical states \((0,1,7)\), their composite is \((0,0,7)\) when \(ab=0\), and \((1,7,7)\) when \(ab=1\). Starting at zero, the state becomes seven exactly when there has been a consecutive pair of occurrences of \(c\). Otherwise it is the indicator of whether the last symbol was \(c\). State seven is absorbing at the two-letter boundaries.

For raw bits \((x_2,x_1,x_0)\) of the state, regard a vector coefficient as its three-bit integer. In the monomial order \((1,x_0,x_1,x_0x_1,x_2,x_0x_2,x_1x_2,x_0x_1x_2)\), the two letter differences have coefficients
\[
 E_0+E_1=(1,2,5,0,6,0,0,0),\qquad G_0+G_1=(0,1,6,0,7,0,0,0).
\]
They are affine. The constant parts \(E_0,G_0\) have state degree at most three. If \(a,b\) are jointly quadratic in clock and high state parameters, each letter has joint degree at most three. Select between them with the low clock slot \(\ell\). This produces joint degree at most four. Every realized letter is ordered on the entire chain. In a larger physical register one can keep an arbitrary common higher prefix, and let \(a,b\) depend on that prefix: order holds inside its fixed blocks and between successive blocks.

## A full trace check with no cubic address row

Let \((L_{j,1},L_{j,2},L_{j,3})\) be the literal values of clause \(j\) in the proposed trace or assignment. These are affine in the raw variables. Use one challenge bit per clause. In the reflected Gray order on this cube, consecutive addresses change exactly one Gray coordinate, and every coordinate changes somewhere. Each \(\gamma_j(r)\) is affine in the raw binary clock \(r\). Use the symbol
\[
\tau(r)=\left(\sum_j\gamma_j(r)(L_{j,1}+L_{j,2}),\ \sum_j\gamma_j(r)(L_{j,2}+L_{j,3})\right).
\]
These are the two [quadratic Gray taps](./ordered-rectangular-influence.md). Consecutive symbols are equal at a change of coordinate \(j\) precisely when clause \(j\) has all three values equal. Thus the proposed assignment satisfies every NAE clause exactly when there is no repeat.

Use high clock field \(c=00,01,10,11\) followed by the Gray address and the low slot bit. In scan \(c\), give the two-letter detector parameters \(a=1+\tau_1+c_1\) and \(b=1+\tau_2+c_2\). Joint degree is unchanged by the scan field, since its bits enter these parameters affinely. The first scan starts at state zero. Each later scan begins with symbol \(00\ne c\), which resets the previous-symbol bit to zero while retaining an earlier failure. Hence the detector exits in state 0 or 1 if all clauses are satisfied, and state 7 if any clause fails.

The same word has exact rank two on the full raw chain when the assignment satisfies all clauses, and exact rank one otherwise. Its first pair of letters is always \(G_1\circ E_1\), with full-chain image exactly \(\{1,7\}\). The first hit therefore leaves the live track at the correct previous-match state. The other track anchor is always seven. The two tracks stay distinct precisely until the first repeated distinguished symbol, when the live track also reaches seven. No leading reset or end cap is needed for this rank statement.

An arbitrary Boolean gate trace can be reduced to such a clause system. Use a gate-equation 3-CNF with any shorter clause padded by duplication. A 3-disjunction \(A\lor B\lor C\) is \(\operatorname{NAE}(A,B,C,0)\). For each such clause introduce a separate existential bit \(u\) and replace it by \(\operatorname{NAE}(A,B,u)\) and \(\operatorname{NAE}(1+u,C,0)\). If the original literals are all zero, the first clause forces \(u=1\) and the second fails. If \(C=1\), the second clause always passes and one can satisfy the first. If \(C=0\) and either \(A\) or \(B\) is one, choose \(u=0\). One verifies a complete proposed trace including those auxiliary bits. A deterministic old circuit has a unique accepted output; the auxiliary clause witnesses need not be unique. For an adjacent move, verifying the current work state equals the decoded source means a second copy of an already executed valid trace cannot execute that move again.

The detector can be reflected by conjugating its three state bits with simultaneous complement. This swaps the numerical sides of accepted and rejected codes while preserving order. A direction bit can choose that conjugation by affine substitution without increasing joint degree. The remaining integration problem is to prepare the detector from a canonical arithmetic state and transfer its result into a guarded arithmetic round without an extra degree for mode selection.

The two-slot checker cannot generally be made cubic while retaining this interface. Suppose the first slot depends only on parameter \(a\), the second only on \(b\), and the composite returns the same canonical non-hit result when \(a=0\) independently of \(b\). Testing the pair with independent quadratic tap monomials, any nonconstant state coefficient in \(G_0+G_1\) creates a term of degree at least four after multiplication by the slot bit and the tap monomial for \(b\). The contrast vanishes on the first-slot image of the canonical states for \(a=0\), and is nonzero somewhere on the image for \(a=1\) because the detector distinguishes a hit. Thus it cannot be constant. A different interface or a cancellation across modes is needed to reserve another degree for a global mode selector.

## Why direct rank selection cannot use the same degree budget

Suppose \(k\ge3\) symbols select fixed nondecreasing maps on a whole finite chain, all of rank \(r\), and a two-letter product retains rank \(r\) exactly when its symbols differ. Write \(y^i_1<\cdots<y^i_r\) for the image of letter \(i\), and \(c^j_1<\cdots<c^j_{r-1}\) for the breakpoints between successive fibres of letter \(j\). The two-letter product retains rank \(r\) if and only if
\[
y^i_t<c^j_t\le y^i_{t+1}\quad\text{for all }t.
\]
All letters other than \(i\) have every corresponding breakpoint in these intervals. A failure for \(i\) against itself therefore makes at least one of its cuts uniquely smallest or uniquely largest among the symbol cuts at that position. There are at most two such extrema per position, giving \(k\le2(r-1)\). For four symbols, rank two cannot work. Rank three is possible at width eight: the four sets of cuts are \((1,5),(2,4),(2,6),(3,5)\), and their respective images are \((1,3,6),(0,4,6),(0,3,5),(0,2,7)\).

Moreover, for any two letters \(j,j'\) and neighboring cut indices \(t,t+1\), choose a third symbol \(i\) different from both. The inequalities against its image give \(c^j_t\le y^i_{t+1}<c^{j'}_{t+1}\). Thus cuts at different indices cannot coincide. A unique extreme cut is an isolated breakpoint among all letters. At that input the bitwise xor of the letters changes because exactly one letter changes. For four letters selected by two bits, this xor is precisely the mixed coefficient of their two selection bits. It is nonconstant as a function of the raw state. Substituting two independent quadratic taps, for instance two products of disjoint variable pairs, therefore gives a joint term of degree at least five. The two-slot checker avoids this direct one-letter selection constraint.

[Lean](./QuarticGrayTraceValidation.lean) checks the full-chain order, the canonical transition, the exact image of the first pair, the affine parameter differences, and the scan recurrence. The Gray address construction, the reduction from gate constraints and the general rank obstruction are written arguments. [Axiom audit](./quartic-gray-trace-validation-audit.log)
