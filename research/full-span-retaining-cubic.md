# Polynomial cuts with large fibres under a spanning retention guard

Fix an odd prime \(p\). Let the letters of a full binary-addressed word on the numerical \(s\)-bit state chain be Boolean, nondecreasing, and triangular in decreasing significance. The decoder rows are explicitly given joint cubics over \(\mathbb F_p\). Write \(A_j\) for the difference of output row \(j\) between the two possible values of its own raw bit, at fixed clock and higher raw prefix. Thus \(A_j=1\) means retention and \(A_j=0\) means reset.

Let \(i\) be the last row whose own derivative depends on any raw state bit. Suppose the least significant state bit in the support of \(A_i\) is \(b\ge2\), and suppose \(x_{b-1}x_b\) has a nonzero coefficient in \(A_i\). Assume that the set \(A_i=1\) affinely spans \(\mathbb F_p^{m+b}\) in the \(m\) binary clock and \(b\) upper state coordinates. Then arbitrary interval endpoints, rank-one testing, and the canonical suffix cut with a polynomial-time terminal taboo test are computable deterministically in polynomial time. There is no bound on a letter fibre, the full product rank, or the number of possible start states. The width and horizon may both be exponential.

The span condition is a coefficient test. An affine form \(L\) vanishes on the retention set exactly when \(A_iL=0\) as a function on the joint binary cube. In a squarefree coefficient basis this is a homogeneous linear system in the coefficients of \(L\). The full-span condition is that its kernel is zero.

## A bounded-fibre upper trajectory

The image of the upper raw prefix through \(i-1\) is injective when restricted to the retention slice \(A_i=1\). If two retaining raw prefixes \(u<v\) gave the same higher output, take own input bit one at \(u\) and zero at \(v\). The pair is ordered on input and reversed at row \(i\), a contradiction.

For every fixing of the clock and the raw prefix through \(b-2\), at least one choice of \(x_{b-1},x_b\) is retained. The coefficient of \(x_{b-1}x_b\) is independent of the fixing, since the whole derivative is quadratic. For that choice, every raw extension up to row \(i-1\) is still retained because the derivative reads no bits below \(b\).

Consider a fibre of the prefix output through row \(b-2\) at a fixed clock. Each raw prefix in that fibre contributes at least \(2^{i-1-b}\) retaining extensions through row \(i-1\). All of their higher outputs through row \(b-2\) are the same by triangularity. There are at most \(2^{i-b+1}\) extensions of this common output through row \(i-1\). Injectivity on the retention slice bounds the fibre size by four.

The [compact radix trajectory algorithm](compact-radix-trajectories.md) therefore applies to the prefix through \(b-2\), with one-bit closed blocks and fibre cap four. Rows \(b-1,b\) can then be annotated as two additional one-bit components, using the bounded-state grammar rule. This gives a polynomial-size grammar of the trajectory through row \(b\), from any initial raw state and on the desired interval. Its labels include the true upper \(b\) state bits before each slot. 

## The rest of the word has only a bounded number of reset depths

Fix the clock and raw prefix through \(b\) in the retention set. All extensions through \(i-1\) are retained. Their images above \(b\) agree and their images through \(i-1\) are injective. The remaining raw bits range over a full suffix block of size \(2^{i-1-b}\), and there are exactly that many possible output suffixes. An increasing bijection on this block is the identity. Thus every \(A_j\) for \(b<j\le i\) is one at all retained upper prefixes, independently of lower raw bits.

In the squarefree expansion of any such quadratic \(A_j\), the coefficient of a term involving one lower raw bit \(x_\ell\) for \(\ell>b\) is affine in the clock and upper \(b\) bits. A coefficient of a product of two lower bits is constant. All these coefficients vanish on the retention set, since there \(A_j=1\) identically on the lower cube. The span assumption forces them to be identically zero. Consequently every \(A_j\) with \(j>b\) depends on the clock and upper \(b\) bits only. This includes \(j>i\) by the choice of \(i\).

For any clock and fixed raw prefix through \(b\), consider the induced triangular map on the tail. It is ordered because its higher outputs agree for all those raw inputs. If one tail row \(j\) retains at that clock and upper prefix, it retains at every raw tail. The same retaining-prefix injection shows that the higher tail prefix must then map increasingly and bijectively to its whole range. It follows that all earlier tail derivatives are one at this clock and prefix. Thus the tail retention indicators are nested. Their differences, with a constant one before the tail and zero after it, are disjoint Boolean quadratic indicators for the earliest reset depth or for identity. Each nonzero indicator has density at least \(1/4\) on the joint binary upper and clock cube. There are therefore at most four distinct modes.

Divide the tail into consecutive bands starting at the possible reset depths. The rows above the first such depth stay fixed. Within every band, a slot either retains the whole band or resets all its bits at once. On a reset a given row is a function only of earlier raw bits and the clock. It may read earlier bits of its own band.

## Sampling the last sufficient resets

Add the constant number of tail-mode polynomials to the clock observation rows when constructing the grammar of the higher trajectory. They are quadratic and Boolean in the upper bits and clock, so the [bounded affine observation theorem](odd-prime-ordered-word-products.md) supplies only constantly many more clock forms. A label of the resulting annotated grammar determines the tail mode at its slot. Compute the reset counts of each band on the grammar, capped at \(s\). The grammar's ordered interval structure locates the last required resets by rank selection and returns their actual numerical addresses.

For a band of length \(w\), after \(w\) common resets its final contents are independent of its earlier value, given the trajectory of all higher bands. At each reset the first bit uses no old bit of its band, and by induction the first \(r\) bits use no initial band bits after \(r\) resets. Between resets every bit stays fixed. Thus to evaluate a band at a target layer, obtain its last \(w\) reset addresses or all of them if fewer, query the higher state at each sampled address, and replay the updates chronologically. Use an arbitrary initial band word for \(w\) sampled resets and the supplied initial word when fewer exist. Evaluating the writes uses the actual raw clock at each sampled slot, even though the mode grammar could have a different representative address for its label.

The number of bands is at most four. Recursing on the earlier bands at only polynomially many sampled addresses per query therefore gives a polynomial-time point evaluator. An arbitrary upper and lower clock endpoint can be handled by splitting the interval into aligned binary cubes and passing the recovered state between them. The coefficient identities already established on the full clock cube persist under those restrictions. Order and suffix evaluation then give the stated rank-one and canonical cut algorithms.

## A rank-one example with large letter fibres

Let \(s\ge3\) and use the guard \(A=x_1x_2+t_0(1-x_2)\), where \(t_0\) is the most significant clock bit. At \(t_0=0\) only raw upper word \(11\) retains. At \(t_0=1\) the words \(00,10,11\) retain. The latter three affinely span their clock slice, and the retained point at \(t_0=0\) lies outside that slice. All other clock bits are free on the support.

The two upper output rows are \(t_0 x_1\) and \(t_0 x_2+(1-t_0)x_1x_2\). This is the triangular map \((0,0,0,1)\) at \(t_0=0\) and identity at \(t_0=1\). Give every tail row the polynomial \(A x_j+(1-A)t_0\). Within each fixed upper input the tail is identity or a constant. At \(t_0=0\) all three merged raw upper groups have constant-zero tails. At \(t_0=1\) the upper map is injective. The whole decoder is joint cubic.

Two consecutive leading slots at \(t_0=0\) send every state to zero. In the first slot the upper part ends in \(00\) or \(01\), and both are reset by the next slot. The full product has rank one, each letter has at least two distinct upper outputs, and some letter fibre has at least \(2^{s-2}\) states. The spatial quadratic coefficient of \(x_2x_j\) in a tail row depends on \(t_0\). This gives a family beyond both the bounded-fibre class and the static spatial quadratic part.

The order-based retaining injection is the same finite argument checked in [OrderedRetainingBlock.lean](OrderedRetainingBlock.lean). The spanning-support reduction and tail endpoint algorithm above are written proofs, using the previously checked radix arithmetic.
