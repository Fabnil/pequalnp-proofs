# Mixed-modulus depth-two lower bounds for coherent cuts

There is one uniformly constructible family of safe ordered words with exact full product rank one and constant physical width. Its decoder is jointly cubic over \(\mathbb F_2\) on the full raw state and clock cube. For every fixed finite set of allowed moduli, each depth-two coherent cut for this family requires \(2^{\Omega(n)}\) gates for all sufficiently large \(n\). The exponent may depend on the allowed moduli. The circuit basis also permits unbounded fan-in AND and OR, constants, and negations. Depth counts the AND, OR, and modular layers, with literals and negations free. The modular gates test equality to zero, possibly with a final output negation. The same family gives a quasipolynomial gate lower bound at any fixed depth with \(o(\log^2 n)\) arbitrary symmetric gates.

For an explicit indexed list of monomials, the description occupies \(N=O(n\log(n+2))\) bits, including the address lengths and binary horizon. The depth-two bound in terms of this size is \(2^{\Omega(N/\log(N+2))}\). The graph does not depend on the allowed moduli or depth.

## One family of projected probes

Use two \(n\)-bit pins \(x,y\), a binary pin \(q\), and a choice bit. On the first choice the verdict is
\[
I_q(x,y)=\left[\,q\mid \sum_{i=1}^n x_i y_i\,\right]
\]
for \(2\le q\le n+1\), and zero otherwise. Each fixed \(q\) in this range is a literal restriction of the pins. A binary fan-in verifier for this branch uses \(O(n)\) gates. Form the \(n\) conjunctions and add them in a balanced tree. At the \(j\)-th level there are \(O(n/2^j)\) additions of \(O(j)\)-bit quantities. Binary long division of the resulting \(O(\log n)\)-bit sum by the \(O(\log n)\)-bit divisor uses \(O(\log^2 n)\) gates by testing and subtracting the divisor at each step.

For the second choice let \(k\) be the largest power of two with \(k^2\log_2 k\le n\), using an arbitrary convention for the finitely many small sizes. Put \(h=\log_2 k\). On \(k^2 h\) pins of \(x\), form \(kh\) disjoint parities of \(k\) bits each. Group those parities into \(k\) ANDs of \(h\) bits and take the parity of the \(k\) outputs. This is \(f_{k,h}\) in Chattopadhyay and Hansen's Theorem 1. The circuit still has \(O(n)\) gates and \(\log k=\Theta(\log n)\). [Chattopadhyay and Hansen, *Lower Bounds for Circuits with Few Modular and Symmetric Gates*](https://www.cs.au.dk/~arnsfelt/Papers/fewmodsym.pdf)

Run the [shared quantified-probe construction](ordered-quantified-probes.md) with one unused existential bit and this verifier as matrix. Its source width is eight. Each pin block has the same designated entering and exiting trajectory, and the probe address is a literal projection of the pins with constants. The [cubic compiler](cubic-polynomial-width-compiler.md) and [rank-one prefix](cubic-live-reset.md) preserve the two forcing witnesses and the literal projection. The old designated start is band zero at the neutral scratch rank, so start the compiled graph from the entire raw state chain. All starts synchronize to the live initial state. The final forbidden set is the checkpoint encoding of the source forbidden set.

The constant source width makes the physical width and both factor-list lengths constant. Evaluating a factor uses constantly many copies of the old transition circuit. At this width the phase table has constant size and the old phase uses a constant number of clock bits besides the pins. Hence the factor evaluator has \(O(n)\) gates. Its binary-field check uses \(O(n)\) clock bits and monomials, since each gate equation has a bounded number of terms and one challenge tap multiplies each equation. The guard and startup alter only constantly many fixed expressions. The state width is constant, and the binary address and horizon lengths are \(O(n)\). Indexing a variable in each bounded-degree monomial takes \(O(\log(n+2))\) bits. These facts give the stated description bound.

## A modular top gate

Fix the allowed finite set of moduli. Choose a prime \(q\) coprime to their product. For all sufficiently large \(n\), fix the choice bit and modulus pins to restrict any proposed cut to a circuit for \(I_q\). Every bottom gate is a Boolean function of a single bounded-weight integer linear form. AND and OR have that form after deleting repeated literals. A modular bottom gate can reduce the coefficients of repeated literals modulo its own modulus. Constants, literal projections, and complementation fit the same representation. The weight bound is independent of \(n\).

Tomar's Theorem 3.3 gives an exponential gate lower bound for \(I_q\) and its complement with a \(\operatorname{MOD}_m\) top gate and these bottom gates when \(\gcd(m,q)=1\). The size bound allows weighted inputs modulo \(m\) and covers the ordinary zero-residue test and its complement. This handles any modular top gate allowed by the fixed basis. The invoked theorem is the unconditional composite-modulus part of the preprint. The author reports a Lean proof of that part. [Tomar, *Lower bounds for inner product and Kronecker powers*, Theorem 3.3](https://arxiv.org/html/2612.00720v4#S3.Thmtheorem3.3)

## An AND or OR top gate

The same \(I_q\) is exponentially hard with an AND or OR top gate over bounded-weight symmetric bottom gates. The following rectangle proof handles both cases.

Use \(r=\lfloor n/(q-1)^2\rfloor\) blocks. Restrict the \((q-1)^2\) coordinate pairs of block \(i\) to
\[
x_{i,a,b}=[X_i\ge a],\qquad y_{i,a,b}=[Y_i\ge b],
\qquad 1\le a,b\le q-1 .
\]
Here \(X,Y\in\mathbb F_q^r\) have their representatives in \(\{0,\ldots,q-1\}\). Set all remaining bit pairs to zero. The sum on block \(i\) is the integer product of the two representatives, so the restricted matrix of \(I_q\) tests whether \(X\cdot Y=0\) in \(\mathbb F_q\).

For a bottom predicate \(g(x,y)=H(\ell(x)+u(y))\), group \(x\) by the integer value \(v\) of \(\ell(x)\). Its one set is the disjoint union of rectangles \(\{\ell(x)=v\}\times\{H(v+u(y))=1\}\). The same holds for its zero set. There are \(O(n)\) values of \(v\) for bounded weights. These remain rectangle covers on the restricted domain \(X,Y\).

Let \(A\times B\) be a nonempty rectangle of either color for the field test. Choose a basis of \(\operatorname{span}B\) from \(B\), of size \(d\). The map taking \(X\) to its \(d\) dot products with these basis vectors is surjective. Every fibre has size \(q^{r-d}\) and \(|B|\le q^d\). On a zero-dot-product rectangle, these dot products are all zero, so the area is at most \(q^r\). On a nonzero-dot-product rectangle, every one of the \(d\) values must be nonzero, so the area is at most \(q^r(q-1)^d\le q^r(q-1)^r\). On the whole domain both colors contain a constant fraction of its \(q^{2r}\) inputs. For each nonzero \(X\), its dot-product map on \(Y\) takes every value equally often. Each color therefore needs \(2^{\Omega_q(r)}\) monochromatic rectangles in any cover.

For an OR top gate, every rectangle in a bottom one's cover lies in the output one set. For an AND top gate, use the bottom zero covers. Therefore the circuit needs \(2^{\Omega_q(r)}/O(n)=2^{\Omega_q(n)}\) bottom gates. Output complementation exchanges the two cases. This completes the depth-two proof.

## Few symmetric gates at larger depths

Fix the second verdict by setting the choice and unused pins to constants. A cut then restricts to \(f_{k,h}\) with \(h=\log_2 k\). Chattopadhyay and Hansen's Theorem 1 requires \(k^{\Omega(\log k)}\) gates for constant-depth circuits computing this function with \(o(\log^2 k)\) arbitrary symmetric gates in addition to the Boolean gates. This permits mixed modular gates, including a varying modulus. Since \(\log k=\Theta(\log n)\), the same graph family requires \(n^{\Omega(\log n)}\) gates in the stated range. [Chattopadhyay and Hansen, Theorem 1](https://www.cs.au.dk/~arnsfelt/Papers/fewmodsym.pdf)
