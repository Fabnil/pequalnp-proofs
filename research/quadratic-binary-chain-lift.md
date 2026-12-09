# One-scratch quadratic lift of succinct ordered words

Let the logical chain have \(W=2^s\) states, with \(s\ge1\). Use \(s+1\) physical bits and encode logical state \(v\) as \(2v\), leaving a zero scratch bit at the bottom. Every elementary adjacent merge has a macro of at most \(2s+2\) nondecreasing maps of the entire physical chain. Each output coordinate of each map has exact state degree at most two over any field. On the encoded chain the macro applies the specified merge and fixes all other states.

Any succinct ordered word consequently lifts to state degree two on \(2W\) physical states. The address decoder uses the original decoder and polynomial-time computation, even when the logical chain is exponential in the description length. The clock overhead is \(O(\log W+\log\log(W+2))\) bits. An initial scratch reset ensures the full product rank equals the original rank. Safety and forced probe labels are preserved.

## Exact adjacent merge

In the formulas below, the displayed pair is an adjacent higher and lower bit. Bits above the pair are left fixed. The tail consists of all bits below the pair.

Fix an upward move from \(j\) to \(j+1\). Let \(k\) be the number of trailing ones of \(j\), so \(0\le k<s\). The states have a common high prefix strictly above data bit \(k\). Set the lowest scratch bit \(b\) to one, then AND it with each literal of this common prefix. These maps of degree at most two change only the lowest bit. For each fixed high prefix they are either the identity or constant on that pair, so they are nondecreasing. The marker tests equality of the high prefix.

For each of the \(k\) lower data bits in increasing order of significance, propagate the marker up one position. If the next data bit is \(u\) and the marker just below is \(b\), set

\[
(y_u,y_b)=(ub,u),\qquad y_t=b\lor x_t\quad\text{for each tail bit }t.
\]

In input pair order \(00,01,10,11\), the output prefixes are \(00,00,01,11\). The second and fourth blocks have maximal tails, and the first and third preserve the tail. The map is nondecreasing across and within all four blocks. On the encoded states the marker invariant is that \(b=1\) implies the whole tail is ones. This holds at the bottom. The map preserves the tail on these states, saves \(u\) in the old marker position and updates the marker to \(ub\), so the invariant continues to hold. The \(k\) saved data bits remain in order, shifted down one position. The marker now tests that the high prefix matches and that all \(k\) lower data bits are one.

Let \(a\) be data bit \(k\), immediately above the marker \(b\). Apply

\[
(y_a,y_b)=(a\lor b,ab),\qquad y_t=(1-b)x_t+ab\quad\text{for each tail bit }t.
\]

The output prefixes are \(00,10,10,11\). The first and third blocks preserve the tail, the second has the minimum tail, and the fourth has the maximum tail. In particular the second block's constant zero tail comes before every tail in the third block. On our states with \(b=0\) this is the identity. If \(a=b=1\), the tail consists of ones by the invariant, so that state is fixed as well. The remaining case \(a=0,b=1\) identifies exactly \(j\). The map sends it to \(a=1,b=0\) with all lower data zero, which is the transformed code of \(j+1\).

Clear the marker with \(y_b=0\) and \(y_t=b\lor x_t\) for the tail, retaining all higher bits. The two consecutive \(b\)-blocks map to the same \(b=0\) block with the first tail preserved and the second maximal. This preserves the tail on our states. Move the saved data back up, highest first, each into an adjacent known-zero scratch bit. For that higher scratch bit \(u\) and lower data bit \(b\), use

\[
(y_u,y_b)=(u\lor b,u),\qquad y_t=(1-u)x_t\quad\text{for each tail bit }t.
\]

The output prefixes are \(00,10,11,11\), with the first two tails preserved and the last two equal to zero. This gives a nondecreasing map. On \(u=0\) it moves the data bit up, clearing its old position and preserving the rest of the data. After \(k\) such steps every state is again encoded with scratch zero. The macro length is \(1+(s-k-1)+k+1+1+k=s+k+2\le2s+1\). Each displayed formula is quadratic over any field using \(u\lor v=u+v-uv\).

The same upward macro works on odd codes \(2v+1\) by adding a final reset of the lowest scratch to one. Bitwise complement reverses the physical chain and sends the odd code of \(v\) to the even code of \(W-1-v\). Conjugating every letter of the odd-code upward macro for \(W-1-j\mapsto W-j\) by that complement implements the downward move \(j\mapsto j-1\) on even codes. The conjugation preserves order and degree, giving length at most \(2s+2\).

## Succinct factorization and cut transfer

Given a nondecreasing logical map \(f\), scan \(j=W-1,\ldots,1\), applying \(j\mapsto j-1\) whenever \(f(j)=f(j-1)\). The descending scan collapses each fiber to its first point. A point \(j\) represents a fiber exactly when \(j=0\) or \(f(j-1)<f(j)\). This test takes at most two evaluations of \(f\).

Next scan representatives \(j\) in increasing order. If \(f(j)<j\), apply the downward merges at consecutive sources \(j,j-1,\ldots,f(j)+1\). No earlier representative is in the way. It is either at its smaller target or at an original position no greater than its smaller target. Later representatives are still above \(j\). Then scan representatives \(j\) in decreasing order. If \(f(j)>j\), apply the upward merges at consecutive sources \(j,j+1,\ldots,f(j)-1\). A later representative is at its output, which is higher than \(f(j)\). An earlier representative is still below \(j\), since it either moved left or has yet to move right. Each original fiber now lands at its output.

For direct addressability use one phase field, one \(s\)-bit representative field, one \(s\)-bit candidate source field, and a slot in a padded \(O(s)\)-step adjacent-merge macro. Iterate fields in decreasing order by complementing their numerical indices. In the collapse phase use only one candidate source value per representative field. Pad unused tuples by identity. At one micro-address, the choice of elementary merge uses only \(f(j),f(j-1)\), the phase, and comparisons of the fields. Its macro letter is determined in polynomial time. The decoder requires neither the whole table nor the rank.

Encode starts, forbidden states and the probe with the even code. Place the probe at a macro boundary. Each trajectory from an encoded start or from the encoded probe reproduces the corresponding old trajectory at every macro boundary, so the transformed graph remains safe. On a safe graph, reachability from the starts and the complement of reachability to forbidden states both define coherent cuts. A forced one thus has a prefix witness from a start, and a forced zero has a suffix witness to a forbidden state. Either witness transfers at the corresponding macro boundary. A single initial reset of the lowest bit maps the whole physical chain onto the even codebook. With this reset the physical rank at each logical boundary equals the old logical rank.

For an original chain of size \(m\ge2\) that is not a power of two, take \(W=2^{\lceil\log_2m\rceil}\). Extend each logical letter by identity on the \(W-m\) new high states. They are excluded from the start and forbidden sets. The range of the original states stays below them, so this preserves monotonicity and the forced probe label. The lifted width is \(2W<4m\), and the final physical rank is precisely the original rank plus \(W-m\). For \(m=1\) the identity word suffices and a constant-width encoding is immediate. Padding an ordinary logical chain with high fixed states also gives retained physical rank fraction arbitrarily close to \(1/2\). The lifted transitions are allowed to expand adjacent distances.

Starting with the polynomial-width [ordered quantified compiler](ordered-quantified-probes.md) gives PSPACE-hard forced labels on polynomial physical width, with fixed-time state degree two and a polynomial-time binary address decoder. The lift also works with exponential logical width. The degree guarantee fixes time before considering the state polynomial.

## Exact rank is PSPACE-hard at state degree two

Use the same quantified compiler with forbidden states in its upper interval \([F,M]\). Keep the suffix from its forced probe \(a\). Add an absorbing top sentinel \(z=M+1\) to this suffix. Prepend the ordered reset that sends every state except \(z\) to \(a\) and fixes \(z\), and append the ordered threshold map \(u\mapsto\mathbf 1[u\ge F]\). The full product has rank two exactly when the probe suffix ends below \(F\), since the sentinel always maps to one. On a safe forced probe this is exactly label one. Otherwise the product has rank one.

Extend this logical word by identity on higher states up to a power-of-two width \(W\), then apply the lift with its initial scratch reset. For \(m=M+2\) logical states before padding, the only possible physical ranks are \(W-m+1\) and \(W-m+2\). Distinguishing adjacent ranks is therefore PSPACE-hard even at polynomial physical width. For any fixed \(0<\varepsilon<1/2\), choosing \(W\ge m/(2\varepsilon)\) makes both possible ranks at least \((1/2-\varepsilon)2W\). Rank threshold testing is in PSPACE by simulating each consecutive pair of start states with a binary clock counter and counting how many adjacent final outputs differ. Thus rank threshold testing in this fixed-time degree-two class is PSPACE-complete under the stated retained-rank promise.

## Capacity limits

If every code point of a fixed \(s\)-bit codebook \(C\) can be moved while all other code points remain fixed by a macro of length at most \(L\) and letter degree at most \(d\), then

\[
|C|\le\sum_{j=0}^{\min(s,d^L)}\binom{s}{j}.
\]

For the macro affecting \(c\), subtract an input coordinate from the corresponding changed output coordinate of the composite. The polynomial vanishes on the other codes, is nonzero at \(c\), and has degree at most \(d^L\). After normalizing, the polynomials give all point indicators on \(C\). Their number is bounded by the dimension of the restricted degree-\(d^L\) space. Constant-length quadratic macros can therefore encode at most polynomially many logical points in the number of physical bits. If the physical width is polynomial in \(|C|\), the degree budget satisfies \(d^L=\Omega(s)\) by the entropy bound for a Hamming ball. At degree two this requires \(L\ge\log_2 s-O(1)\).

For \(W=2^s\ge8\), a full binary physical chain supporting all adjacent merges at state degree two needs at least \(2W\) states. A physical width \(W\) would make the codebook the entire chain. On that chain a nonidentity quadratic letter has rank at most \(3W/4\) by the [individual-letter rank bound](binary-state-degree-defect.md). No nontrivial macro can then have the rank \(W-1\) of a single adjacent merge. The next possible full binary width is \(2W\), attained by the construction above.

The ordered transformation monoid and its adjacent idempotent generators are classical. The construction here uses a quadratic implementation of each generator on a full binary chain, with one scratch bit. [Background on finite-chain transformations](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/20D20DCF45358878DB27AD1E16CE1163/S0017089505002648a.pdf)

Lean checks the four ordered local blocks and their exact effects under the marker invariant. The whole macro, succinct factorization and complexity transfers are proved above. [Lean](OrderedScratchBlock.lean) · [Axiom audit](ordered-scratch-block-audit.log)
