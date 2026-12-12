# Exact rank of iterated ordered quadratic maps

Given a 3-CNF \(\varphi\) on \(h\) bits with \(m\) clauses, a polynomial-time construction produces a nondecreasing map \(F\) on a full binary chain with \(h+O(m^2)\) bits, and an exponent \(L+1=7m+1\), such that
\[
\bigl|\operatorname{im}(F^{L+1})\bigr|=2^h+\#\operatorname{SAT}(\varphi).
\]
Each output bit of \(F\) has exact degree at most two over every field. The time decoder ignores the clock, so the joint time-state degree also is at most two. The hardness is for exact product rank, with unconditional polynomial-time evaluation of an individual trajectory.

## Ordered copies

The high field \(x\in\{0,1\}^h\) is unchanged. In each fixed high block, the map on the \(b\)-bit low field \(y\) is specified by a partial function \(p_x\) on its bit positions, indexed in increasing numerical significance. The function \(p_x\) is strictly increasing on its domain, and the domain is a most-significant suffix of the bit positions. It sends an input bit \(y_i\) to output position \(p_x(i)\) and every unoccupied output position to zero. The resulting map is nondecreasing: if two low inputs differ first at position \(i\), then all differences vanish when \(i\) is outside the domain, and the first output difference is at \(p_x(i)\) with the unchanged sign otherwise. Lexicographic comparison of the preserved high \(x\) fields gives monotonicity across different high blocks.

An initial bit contributes to the image after \(k\) steps if and only if its successive copies are defined for all \(k\) steps. Distinct surviving initial bits have distinct destinations because \(p_x\) is injective on its domain. The image size in the high block is two to the power of the number of surviving bits.

## Blocks of bit positions

Set \(L=7m\). Partition the \(b\) low bit positions into consecutive blocks \(B_0,B_1,\ldots,B_{L+1}\), ordered from the highest block to the lowest. Block \(B_j\) has \(n_j=1+12j\) positions, with local coordinates \(0,\ldots,n_j-1\) in increasing numerical significance. Thus
\[
b=\sum_{j=0}^{L+1}(1+12j)=(L+2)(6L+7).
\]
The domain is all positions of \(B_0,\ldots,B_L\). All positions of \(B_{L+1}\) are outside the domain. The top block \(B_0\) consists of just the top low bit at coordinate zero.

For each clause, the following seven phases are assigned to seven consecutive blocks among \(B_0,\ldots,B_{L-1}\). A block's rule is applied to all input coordinates \(v\) in that block. The letters \(a_1,a_2,a_3\in\{0,1\}\) are the values of its signed literals on \(x\), and \(w_1,w_2,w_3=1,2,4\).

- In the first three phases, the destination from \(B_j\) is \(B_{j+1}\) at \(v+w_i a_i\) for \(i=1,2,3\), respectively.
- In the fourth phase, \(v=0\) goes to \(B_{j+2}\) at \(n_{j+2}-1\). Every \(v>0\) goes to \(B_{j+1}\) at \(v\).
- In the last three phases, for \(i=3,2,1\), compute \(z=v-w_i a_i\). If \(z\ge 0\), the destination is \(B_{j+1}\) at \(z\). If \(z<0\), the destination is \(B_{j+2}\) at \(n_{j+2}+z\).

The remaining block \(B_L\) sends every \(v\) to the same coordinate in \(B_{L+1}\). A normal arrival in \(B_j\) comes from \(B_{j-1}\) and has coordinate at most \((n_{j-1}-1)+4=n_j-9\). A skipping arrival comes from \(B_{j-2}\) and has coordinate at least \(n_j-4\). Thus the destinations are valid, and these two sets are disjoint even when comparing different valuations of all the literals. There is no skip from \(B_L\), so every skip remains within the declared blocks.

For fixed \(x\), each translation is strictly increasing in \(v\). When a phase has both skipping and normal destinations, the skipping inputs form its lowest prefix and map into the lower block. The images of two consecutive input blocks are strictly ordered as well. The only possible shared output block between \(B_j\) and \(B_{j+1}\) is \(B_{j+2}\), where the skip from the higher input block goes above every normal arrival from the lower input block. The same reasoning orders images of nonconsecutive blocks, since their output blocks are distinct. This proves the required strict increase of \(p_x\).

Every output bit position admits sources only from one phase, uniformly over \(x\). The disjoint normal and skip ranges prevent a destination from having candidate sources in both phases \(j-1\) and \(j-2\). In a literal phase, fix its two possible pivot maps by setting the literal to zero or one. For a destination row \(r\), let \(Y_{0,r}\) and \(Y_{1,r}\) be the corresponding input coordinates, with an unoccupied row represented by zero. The row polynomial is
\[
F_r(x,y)=(1-a_i(x))Y_{0,r}(y)+a_i(x)Y_{1,r}(y).
\]
Each literal, including a negative literal, is affine, so this has total degree at most two over every field. The test phase and last block have no literal dependence and use only copy rows or zero. The high rows are identity. All row descriptions are obtained from the two explicitly listed maps per phase in polynomial time.

## Surviving top bit

The top bit enters the first clause at coordinate zero in \(B_0\). A trajectory in phase coordinates that enters a clause at zero visits the fourth phase at the nonnegative sum \(a_1+2a_2+4a_3\). A false clause gives zero and skips one block. For a true clause, every normalization subtraction is nonnegative on this trajectory, and it returns to zero at the start of the next clause. Thus the top bit has a path making exactly one block of progress in every step for the first \(L\) phases if and only if all clauses hold. After the final copy phase it is still present in \(B_{L+1}\).

Every other path starts in a block with index at least one. A path that starts there or ever skips a block reaches the dead block early or dies before the target \(L+1\) iterations, since every defined copy increases the block index by at least one. The top bit is therefore the only possible surviving low bit, and it survives precisely when \(\varphi(x)=1\).

For fixed \(x\), the image of \(F^{L+1}\) in its high block has exactly \(1+\mathbf 1_{\varphi(x)}\) states. The high field is preserved, so summing over \(x\) proves the rank formula.

## Complexity and scope

The exponent has \(O(\log(m+2))\) bits, the exact row descriptions are polynomial in the 3-CNF size, and this construction has exponential physical width. Computing rank is \(\#\mathsf P\)-hard under a polynomial-time metric reduction with one subtraction. In the promise model for ordered, time-independent maps of state degree at most two, binary-exponent exact rank also belongs to \(\#\mathsf P\). For an ordered map \(G\), each first occurrence of an image is either at position zero or is a strict increase \(G(i-1)<G(i)\). Guess the state \(i\), test this predicate, and count the successes. Each comparison for \(G=F^N\) takes polynomial time in the decoder description, state length and exponent length by the uniform bound on iterations for a single quadratic ordered letter. With the polynomial exponent above, ordinary explicit iteration also gives the needed comparison. [Iteration bound](quadratic-state-iteration.md)

The threshold \(2^h+k\) compares the number of satisfying assignments to \(k\). In particular the promise rank-one-per-high-block versus greater rank is already enough to decide satisfiability. The argument proves hardness of aggregation across input states. A named trajectory for the constructed family is computable in polynomial time by straightforward iteration, so this construction yields a uniform polynomial-time suffix-safe cut on safe instances.

At joint degree one the exact rank of every word is computable in deterministic polynomial time, even without order. Over \(\mathbb F_2\), the state-linear matrix \(A\) cannot depend on time, since a time-state cross term has degree two. The product of \(N\) letters therefore has the affine linear part \(A^N\). Its rank as a transformation is \(2^{\operatorname{rank}_{\mathbb F_2}(A^N)}\), irrespective of the translation. Recover \(A\) on a single clock fibre from zero and unit inputs, compute \(A^N\) by repeated squaring, and use Gaussian elimination. A Boolean affine function over any other field has the same binary-affine representation over \(\mathbb F_2\): outside characteristic two it depends on at most one bit. This supplies the degree-one algorithm over every field.

Lean checks the separation of normal and skipping arrival ranges, uniqueness of a source phase independent of the literal valuation, order across phase boundaries, exclusion of a skip from a path at its phase budget, and exact clause encoding and undo. The construction of the entire map and the complexity reduction are written proofs. [Lean](CopyPhaseSeparation.lean) · [Axiom audit](copy-phase-separation-audit.log)
