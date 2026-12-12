# A state-dependent obstruction to the quartic alignment step

The [synchronized quartic half-clamp switch](./quartic-half-clamp-obstruction.md) can cut on a work bit after it reaches the carry plane. The natural next step is to promote the highest tail bit \(t=x_{p-2}\) to the next higher output row \(C=x_{p-1}\). Two facts obstruct that step. An affine companion of the copy or carry cell cannot promote \(t\) at all. More generally, a matching new spatial-quadratic correction in both guarded cells still cannot promote it. The second statement allows arbitrary changes to the lower tail and arbitrarily many high workspace rows.

## A constant state slope cannot promote a bit

Let \(F\) be nondecreasing on the full binary numerical chain of \(d\)-bit states. For an input coordinate \(j\), write \(\partial_jF_i\) for the Boolean derivative of output bit \(i\). If all derivatives \(\partial_jF_i\) with \(i>j\) are constant as functions of the remaining state bits, then they are all zero.

Indeed, suppose \(k>j\) is the highest row with derivative one. For every fixing of the other coordinates, the two inputs with bit \(j\) equal to zero and one have the same output prefix above \(k\). The output bit at \(k\) toggles. Monotonicity therefore forces it to equal the input bit \(j\) on both inputs. Now fix all bits below \(j\) and enumerate the \(2^{d-j-1}\) input prefixes above it. Between any two successive prefixes, the input bit resets from one in the first to zero in the second. The output prefix above \(k\) must strictly increase to allow that reset. It has only \(2^{d-k-1}\) possible values, a contradiction.

The same counting proof applies when \(k\) is the highest row with any nonzero derivative. For each fixed raw prefix below \(j\), apply it only to the upper prefixes on which the derivative equals one. There are at most \(2^{d-k-1}\) such upper prefixes. If \(F\) has spatial degree at most two, the derivative on a fixed lower prefix is affine. A nonzero affine function on that slice is constant one or balanced, so the count forces \(k\le j+1\). In the case \(k=j+1\) an active slice must have a balanced derivative in the higher input bits. In particular no spatially quadratic letter can promote \(x_{p-2}\) directly to \(B=x_p\). A companion of the original carry or copy with exactly the same quadratic coefficients has constant derivatives for \(t\) in all higher rows, so it cannot promote \(t\) even to \(C\).

## Matched new quadratic corrections still fail

Fix the three plane bits \((A,B,C)=(x_{p+1},x_p,x_{p-1})\) above \(t\). Consider two replacement primitive maps with these promises.

- Both are ordered on the full raw chain and each state row is spatially quadratic over \(\mathbb F_2\), with all clock inputs pinned. Higher rows may change.
- Relative to the original copy and carry, the two replacements add the **same homogeneous spatial quadratic polynomial** to each of the rows \(A,B,C\). Affine changes need not agree. This is the matched correction that can be selected by the single affine mask for the two primitive slots in the quartic packet.

Neither replacement can promote \(t\) into \(C\). Fix the raw prefix below \(t\) where a promotion occurs. The high prefixes above \(t\) on which the derivative in row \(C\) is one form an affine hyperplane of the full high-prefix cube. The derivative cannot be constantly one by the prefix-capacity argument. Its nonzero linear part agrees in both replacements, since the original cells have no mixed term involving \(t\) in row \(C\). Thus the other replacement has the same hyperplane direction and possibly a different offset. Neither replacement can promote \(t\) further than \(C\), so the two output prefixes above \(C\) are independent of \(t\). Each sends its active hyperplane to consecutive output ranks starting at zero, since the strictly increasing active labels fill all available output prefixes. Between two consecutive active inputs, an inactive input can only take one of their two labels. The same bound at the ends uses the minimum and maximum labels.

If the common slope ignores \((A,B,C)\), choose a fixed higher prefix \(H\) where the copy is active. All eight positions of that block have consecutive output labels starting at a multiple of eight. Hence its low pair \((A',B')\) is affine in the three free bits. In the other replacement the whole block is active or inactive. If active, its low pair is also affine. If inactive, each label is a neighboring active label, namely the last rank of a preceding group of eight or the first rank of the following group of eight. Those ranks have binary low pair \(11\) or \(00\). Thus that replacement's two low rows agree and have the same quadratic signature. This cannot supply the required difference of \(AB\) in one row and \(BC\) in the other.

Otherwise the common slope is nonzero on \((A,B,C)\). Fix all higher bits to a value \(H\). In each replacement the four active inputs of this block map to labels \(4H,\ldots,4H+3\). An inactive input inside the active span also stays in that range. An initial or terminal stretch can use respectively the outside labels \(4H-1\) and \(4H+4\), if the neighboring block exists. Let their lengths be \(\ell,r\). The xor of the high output prefix above \(A'\) over the eight local assignments must be zero because each row has degree at most two. Its deviation from the constant prefix \(H\) is
\[
 (\ell\bmod2)((H-1)\mathbin{\mathrm{xor}}H)\mathbin{\mathrm{xor}}
 (r\bmod2)((H+1)\mathbin{\mathrm{xor}}H).
\]
Where the neighbor exists each difference vector is nonzero; when both exist the vectors are distinct and linearly independent over \(\mathbb F_2\). Thus both lengths are even. Clip the two outside labels to \(4H\) and \(4H+3\). This leaves the four active labels and gives a nondecreasing two-bit output on the local eight-point chain. The change in the low pair is xor with \(11\) on the two even-length edge intervals. Such interval indicators have degree at most two in \((A,B,C)\) and their only possible quadratic term is \(AB\), since the intervals are independent of \(C\). Clipping therefore preserves degree at most two, and changes the packed signature by either zero or the vector \(11\) at \(AB\).

An ordered onto map to four numerical values has three strictly increasing cut positions in \(\{1,\ldots,7\}\). There are 35 choices, and both output bits have degree at most two exactly when the xor of all eight two-bit values is zero.

For each such prefix table \(U\), compute its packed quadratic signature
\[
 \operatorname{sig}(U)=c_{BC}+4c_{AC}+16c_{AB},
 \qquad c_{ij}=U(0)\mathbin{\mathrm{xor}}U(2^i)\mathbin{\mathrm{xor}}U(2^j)\mathbin{\mathrm{xor}}U(2^i+2^j).
\]
The variables \(A,B,C\) have numerical weights \(4,2,1\); each \(c\) is a two-bit output vector. The original copy has signature 1 (the \(BC\) coefficient in \(B'\)). The original carry has signature 32 (the \(AB\) coefficient in \(A'\)). The two keys must have the same slope, and their second components must agree either exactly or after xor with 48, the packed vector \(11\) at \(AB\) accounting for one net clipping correction.

The table gives the possible second components of the key for each nonzero slope. Each row allows both offsets. It arises by enumerating the 35 cuts, applying the parity condition and retaining tables that send the hyperplane to \(0,1,2,3\) in order. The sets are disjoint in every row, including after xor with 48 on either side.

| Slope as a mask on \((A,B,C)\) | Copy differences | Carry differences |
|---:|---|---|
| 1 | 0, 1 | 32, 33 |
| 2 | 0, 48 | 17, 33 |
| 3 | 0, 1, 20 | 32, 33, 53 |
| 4 | 37 | 4 |
| 5 | 1, 20 | 32, 53 |
| 6 | 20, 36 | 5, 53 |
| 7 | 1 | 32 |

The incompatibility occurs above the guarded rows and survives extra high workspace. It leaves open coordinated corrections between the P/C and L/R slot families, state degree above two with a different matching argument, and alignment by more than one letter. Lean checks the prefix-capacity deduction and both finite separation tests. The lifting argument over arbitrary upper rows is proved in the text. [Lean](./SynchronizedTailPromotion.lean) · [Axiom audit](./synchronized-tail-promotion-audit.log)
