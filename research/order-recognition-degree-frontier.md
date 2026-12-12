# Recognizing order for low-degree Boolean decoders

Let the raw state chain be \(0,\ldots,2^d-1\), with numerical binary order. Each of the \(d\) decoder coordinates is given as an explicit polynomial in the raw state and clock bits. Legal clock addresses form an interval in numerical order. Field arithmetic is fixed. On this representation, Boolean range and order are recognizable in deterministic polynomial time at joint degree two over every fixed finite field. At joint degree three, recognizing order is coNP-complete over every fixed finite field, even when each letter has image size exactly two, reads one state bit, and can only decrease at the middle adjacent pair. Each output in the reduction reads at most three clock bits, and each clock bit occurs in at most three output coordinates. Under ETH, the cubic problem in this restricted family has no \(2^{o(d)}\operatorname{poly}(N)\)-time algorithm, where \(N\) is the explicit input length.

For every fixed odd prime field, cubic order recognition has a \(2^{O(d)}\operatorname{poly}(N)\)-time deterministic algorithm. It is therefore polynomial at polynomial physical width, where \(2^d\) is bounded by a polynomial in \(N\). This gives the matching exponential dependence on \(d\) up to constants under ETH. For any field and fixed joint degree \(r\), recognizing a violation at polynomial physical width is in \(\mathsf{RP}\), and has a deterministic quasipolynomial algorithm. These statements concern the order promise of individual letters.

## Quadratic recognition on the full state cube

For a Boolean state or time variable reduce powers using \(z^2=z\). A polynomial of fixed degree \(D\) is identically zero on a Boolean subcube if and only if its restriction vanishes at all inputs of free Hamming weight at most \(D\). Every square-free coefficient is an alternating sum of values at the subsets of its support. Partition the legal interval into \(O(n+1)\) dyadic address cubes, where \(n\) is the address bit length. At degree \(r\), the Boolean range check on each cube is polynomial for fixed \(r\), by testing the degree-\(2r\) identities \(F_j(F_j-1)=0\). A failed check yields a specific legal address and raw state.

For order, choose the carry position of an adjacent comparison \(x,x+1\). The lower and carry state bits become fixed constants for each of the two operands. The higher state bits and the free clock bits are unchanged. Thus \(\delta_j=F_j(t,x)-F_j(t,x+1)\) has degree at most one when the joint degree is two, since all terms using only unchanged coordinates cancel.

In odd characteristic, inspect these differences from the most significant output bit downward. Start with the full free cube of the carry/time choice. At each step restrict to the subcube where higher coordinates were equal. A decreasing comparison exists at row \(j\) on that subcube exactly when \(\delta_j=1\) somewhere, tested by nonvanishing of \(\delta_j(\delta_j+1)\). If no witness is found then \(\delta_j\in\{0,-1\}\) everywhere on the current subcube. Its negative is a Boolean-valued affine function. Such a function is a constant or one literal, because two nonzero coefficients force the four values on the corresponding face to include \(2\) or \(-1\) after fixing the other inputs. Restricting to \(\delta_j=0\) therefore preserves a subcube or removes it entirely. Each carry/time choice requires at most \(d\) iterations. The [affine rigidity and signed comparison](OrderedOddQuadratic.lean) are checked in Lean, and were previously used for the [odd-field endpoint theorem](ordered-odd-field-quadratic.md).

In characteristic two, reduce on each state/address cube. Boolean values give coefficients in the prime subfield by square-free interpolation. To locate a decrease whose first differing output row is \(j\), impose \(\delta_i=0\) for higher rows and \(\delta_j=1\), then check if \(F_j(t,x)=1\) somewhere on that affine solution space. Gaussian elimination followed by quadratic nonzero testing on the affine parametrization gives the [characteristic-two recognition algorithm](ordered-decoder-recognition.md). All carry positions, time cubes, and possible first differing rows can be enumerated in polynomial time.

## Cubic coNP-hardness using integer coefficients

For Boolean values \(a,b,c\), the quadratic polynomial
\[
q(a,b,c)=1-a-b-c+ab+ac+bc
\]
is one when all three values agree, and zero otherwise. The identity follows over the integers by writing it as \((1-a)(1-b)(1-c)+abc\), so the same polynomial is Boolean over every field. A 3-SAT clause \((a\lor b\lor c)\) is satisfiable on its three literal values exactly when there exists a Boolean \(z\) such that
\[
\operatorname{NAE}(a,b,z)\ \,\land\ \,\operatorname{NAE}(1-z,c,0).
\]
If \(a=b\), the first condition forces \(z=1-a\), and the second fails exactly when \(a=b=c=0\). If \(a\ne b\), use \(z=0\). Each clause supplies two quadratic failure flags and one auxiliary clock bit. All bits range over the full Boolean clock cube. For bounded occurrences make a separate copy for each occurrence of an original variable and constrain successive copies to agree. The extra Boolean failure flag is \((u-v)^2\). Each original occurrence bit now appears in a single clause flag and at most two copy-equality flags. Every flag uses at most three clock bits.

Let \(q_1,\ldots,q_m\) be all these flags. Use \(d=m+1\) state bits and denote the highest raw state bit by \(b\). The entire output word in decreasing significance is
\[
F(t,x)=(bq_1(t),\ldots,bq_m(t),1-b).
\]
It has joint degree at most three, with exact degree three for the reduction from formulas with at least one clause. These are explicit bounded-support polynomials. At fixed time, the entire lower raw half maps to one, and the upper half maps to the even integer with high binary word \((q_1,\ldots,q_m)\). These two image points are distinct. The unique possible decreasing adjacency is the one through the middle, and it decreases exactly if all flags vanish. Consequently the decoder is ordered at every address exactly when the original formula is unsatisfiable. A single address and decreasing adjacent pair is a polynomial-length certificate of failure. The local flag identities, the clause splitting and the order of the two-point image are checked in Lean. [Lean](CubicOrderRecognition.lean) · [Axiom audit](cubic-order-recognition-audit.log)

The reduction uses \(O(M)\) clock bits and output coordinates for an instance of \(M\) clauses. The extra copy checks are at most the number of occurrences. A \(2^{o(d)}\operatorname{poly}(N)\)-time recognition algorithm would solve sparse 3-SAT in \(2^{o(n_0)}\) time, where \(n_0\) is the number of formula variables and the sparse instances have \(M=O(n_0)\). The sparsification lemma gives the claimed ETH consequence. [Impagliazzo, Paturi and Zane](https://www.sciencedirect.com/science/article/pii/S002200000191774X)

## True ternary clocks over F₃

The same cubic hardness holds with free clock coordinates ranging over all trits. For each clause with literal values \(l_i\) introduce binary selector variables \(u_i\) and slack variables \(v_i\), with
\[
u_1+u_2+u_3=1,\qquad u_i+v_i=l_i\quad (1\le i\le3)
\]
over \(\mathbb F_3\). On Boolean inputs the first equation chooses exactly one literal, and the second is solvable for its binary slack exactly when \(u_i\le l_i\). The equality constraints for copied variables are also linear. For each linear left-minus-right residual \(L_j(t)\), write the flag \(L_j(t)^2\). It is Boolean at every trit vector and flags every nonzero residual. For each candidate trit \(t_i\), add the flag \(1-(t_i-2)^2\) to reject the third value. Thus the all-zero flags occur exactly at binary solutions, even though every trit address is legal. All flags are of degree at most two. Substitution into the same two-value letter gives cubic hardness on the full ternary clock cube, with identical ETH dependence on \(d\). [Lean](CubicOrderRecognition.lean) checks the selector and slack identities and the Boolean meaning of the two kinds of square.

The quadratic recognition proof also works over \(\mathbb F_3\) on true ternary clock cubes. After eliminating negative differences, the Boolean affine difference is independent of every free trit, since any nonzero affine coefficient on a trit would give all three values. It therefore restricts at most one raw state bit in each iteration. On mixed cubes the analogous reduced interpolation uses clock exponents at most two, and complete ternary-prefix subcubes partition a numerical interval into \(O(n+1)\) pieces.

## Cubic upper bound at small physical width

For binary clocks over a fixed odd prime field, use the [constructive affine observations](odd-prime-ordered-word-products.md) for cubic Boolean outputs. On a complete dyadic clock cube crossed with the full raw state cube, the table of the entire letter is determined by \(O(d)\) explicit affine clock observations. This uses the cubic-unit classification over \(\mathbb F_3\) and Karam's bounded affine-product rank for the larger fixed odd prime fields, as in the cited product theorem. Compute the attainable observation vectors by dynamic programming through the raw clock bits. At each depth retain one reaching prefix per observation vector. Appending one bit adds either zero or its fixed column, so merging two prefixes with equal vectors preserves exactly the attainable offsets. At a final vector evaluate the decoder at its representative address on all \(2^d\) raw states, and test the increasing order of their table. There are at most \(p^{O(d)}\) keys per depth. The method returns an actual violating address and state pair when it rejects. It costs \(2^{O(d)}\operatorname{poly}(N)\) at fixed \(p\), including the preliminary Boolean range check. The same argument applies to the [ternary-clock affine observations](ternary-clock-cut-compiler.md) over \(\mathbb F_3\), using all output rows and the three possible digit increments.

## A bounded-degree test at larger joint degrees

Write \(a_j\) and \(b_j\) for the two Boolean output bits in an adjacent input-state comparison on a fixed carry/time cube. Here \(a_j-b_j\) has degree at most \(r-1\) because their pure free-variable terms cancel. In odd characteristic let
\[
E_j=1-(a_j-b_j)^2,\qquad D_j=((a_j-b_j)^2+(a_j-b_j))/2.
\]
These indicate equality and the decreasing bit comparison respectively, with degree at most \(2(r-1)\). In characteristic two choose \(E_j=1+(a_j-b_j)\) and \(D_j=a_j(a_j-b_j)\). These choices have degrees at most \(r-1\) and \(2r-1\) respectively. The entire decreasing-pair predicate is the Boolean polynomial
\[
P=\sum_{j=1}^{d}D_j\prod_{i<j}E_i,
\]
because at most the first differing row can contribute. Its degree bound is \(D=2(r-1)d\) in odd characteristic and \(D=(r-1)d+r\) in characteristic two. These formulas do not require expanding \(P\) to evaluate it. Compare the two decoded integers at a query assignment. The bit-level expressions for equality and decrease are checked in [Lean](CubicOrderRecognition.lean).

On a Boolean cube a nonzero degree-\(D\) polynomial has nonzero density at least \(2^{-D}\). Pick a maximal-support square-free monomial with nonzero coefficient. Fixing the outside variables preserves that coefficient and still leaves a nonzero function of the supported variables. Each such fixing can be extended to a nonzero point, proving the density bound. Therefore sampling \(O(2^D)\) times per carry/time cube detects any violation with constant success probability, with no false positives. The deterministic alternative tests all points of weight at most \(D\), taking \(N^{O(D+1)}\) time. Both arguments extend to true ternary clocks over \(\mathbb F_3\) using a degree-preserving reduced representative, at most \(D\) supported coordinates and density at least \(3^{-D}\).

In particular for fixed \(r\) and polynomial physical width the violation problem has a randomized polynomial-time algorithm and a deterministic quasipolynomial algorithm, while constant physical width gives deterministic polynomial time. For unrestricted \(d\), the same proofs give parameterized bounds \(2^{O(rd)}\operatorname{poly}(N)\) randomized and \(N^{O(rd+1)}\) deterministic. The algorithms use explicit coefficients or an exact polynomial-time decoder under the given degree and Boolean promises. The Boolean range check above makes the promise checkable for explicit coefficients.
