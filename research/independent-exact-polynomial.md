# Polynomial evaluation at the original alternating queue length

Consider the ordered joint-quadratic independent-overwrite core with a control bit \(c\) and a shifting register of \(w\) bits. The sign alternates on aligned blocks of length \(w=2^k\ge2\). At sign \(e\), the active slice is \(b=e\), where \(b\) is the head of the register. Activity preserves \(c\) and shifts the register left, appending the feedback. Inactivity writes \(f=1-e\) into the control and writes the old \(c\) into the first \(w-1\) register bits, appending the feedback. The endpoint at binary horizon is uniformly computable in deterministic polynomial time, with no assumption on the initial state or the quadratic clock rank.

Use the [four-category block quotient](exact-queue-length-four-state.md) on canonical-fibre cubes. By the [fibre theorem](high-rank-feedback-fibres.md), a dyadic clock cube of polar rank greater than twice the number of other clock channels has this property. Lower-rank cubes use the [low-polar-rank compiler](feedback-clock-channels.md#polynomial-block-products-at-low-polar-rank). Cubes shorter than one full sign block can be evaluated directly. In the following, work on a cube with canonical fibres and use the original queue length.

## The control changes either all template bits or none

Write \(y\) for the \(w-1\) register bits following \(b\). Since the upper output is independent of \(y\) on the inactive slice, fibre constancy makes the feedback independent of \(y\) there. Its derivative in each bit of \(y\) is affine and vanishes for both controls and all values of \(y\) when \(b=f\). Its only possible state slope is thus a fixed coefficient of \(b\). Therefore the feedback is
\[
 h_t(c,b,y)=J(t)+u(t)c+v(t)b+d cb+(b+f)\lambda\cdot y.
\]
Here \(d\) and \(\lambda\) are fixed. Write \(\Lambda=\sum_i\lambda_i\). The projected output on an inactive input of old control \(c\) equals that on the active input \((f,e,c^{w-1})\). Equality of feedback in this common fibre gives, by comparison at the two values of \(c\),
\[
 u(t)=\Lambda+df,\qquad v(t)=(\Lambda+d)f.
\]
Consequently the active feedback is \(J(t)+C c+\lambda\cdot y\), with \(C=\Lambda+d\) independent of the clock. The two controls' complement-template failures are identical when \(C=0\) and complementary on every slot when \(C=1\).

For the old control \(f\) on the all-\(f\) emission template, let \(g(n,j)\) be the failure at slot \(j\) of block \(n\). The raw register on this template is \(e^{w-j}f^j\). As \(j\) ranges over its \(k\) low clock bits, expand
\[
 g(n,j)=q(n)+\ell(n)\cdot j+R(j),\qquad R(0)=0.
\]
The pure clock term \(J(t)\) contributes one quadratic \(q\) in the high bits, affine slopes \(\ell(n)\) coupling high and low bits, and a fixed pure-low part. The template contributes an affine function of the sign and a fixed suffix-sum string indexed by \(j\). Thus \(q\) has the same polar part as \(J\) restricted to the high bits. Set \(L(n)=q(n)\) and \(D(n)=g(n,w-1)=q(n)+A(n)\), where \(A\) is affine. If \(R\) is affine, the set on which all slots agree is the affine subspace \(S=\{n:\ell(n)=\operatorname{slope}(R)\}\), of codimension at most \(k\). If \(R\) is not affine, \(S\) is empty. Testing affinity uses its \(w\)-entry truth table. On \(S\) every slot has value \(q(n)\).

## Physical letters on four ordinals

Use the physical increasing ordinal order \(0,1,2,3\) at each block boundary. For phase \(e=0\), the ordinary letters, indexed by \((L,D)\), are
\[
 I=(0,1,2,3),\quad A=(0,1,2,2),\quad B=(0,1,1,3),\quad E=(0,1,1,2),
\]
in bit order \(00,01,10,11\). At phase one all tables are conjugated by ordinal reflection \(i\mapsto3-i\). The ordinary letters preserve the middle set \(\{1,2\}\). On that set an \(L=1\) sets the state to 1 at phase zero, 2 at phase one. An outer state is moved to its nearest middle state by the first \(D=1\) in its responsible phase (zero for outer 3, one for outer 0). An \(L=1\) at that same address does not change the newly arriving branch. Between special letters an ordinary interval is therefore evaluated using at most one first-\(D\) search and one subsequent last-\(L\) search.

The special letters are as follows, again giving phase zero and using reflection for phase one.

| Case | Mark | Special table |
| --- | --- | --- |
| \(C=0\) | \(n\in S, q=0\) | \((1,1,3,3)\) |
| \(C=1\) | \(n\in S,q=0\) | \((0,1,3,3)\) |
| \(C=1\) | \(n\in S,q=1\) | \((1,1,1,2)\) |

These tables follow by substituting the constant-control correlation into the semantic table \((a,2,d,z)\) of the four-category reduction. In particular, for \(C=0,q=1\) on \(S\) the letter is ordinary, since neither control can match every slot. All occurrence searches for \(L,D\) and their phase restrictions involve one scalar quadratic on an affine subspace.

## The case \(C=0\)

Let \(M=S\cap\{q=0\}\). Every special site has a two-point physical image. Between successive sites \(x<y\) of \(M\), regard the ordinary gap followed by the special at \(y\) as a map of the two image ordinals. It is ordered, hence identity or constant. Find the last constant map by binary search on its second address. This suffices: before the first special compute the ordinary prefix and apply that special. After the last constant, every complete gap transports that ordinal unchanged. Decode it at the last special and process the ordinary tail. No special sites means the entire interval is ordinary.

The collision search uses constantly many primitive clock marks and comparisons. Guess the phases of the two special sites \(x,y\) and certify that \(M\) has no element in \((x,y)\). From the table the old image is known. For each of its two representatives, if it begins outside the middle set, name its first responsible \(D\) site or certify its absence. After middle entry, name its last \(L\) site or certify its absence. One also guesses the phase of each named \(L\). This determines both input ordinals at \(y\), hence whether their images coincide and on which side. The named events and all their absence intervals use only \(M\), \(L=1\), and phase-restricted \(D=1\). Special sites have \(L=D=0\), so these clock marks need no extra exception within a gap.

For completeness, simultaneous absence tests for a constant number of such marks are polynomial. Each is an affine subspace intersected with one quadratic equation. Put its affine subspace in increasing free-bit coordinates, pivoting lower bits first. A mark-free interval between variable physical bounds is bracketed by consecutive marked positions in these coordinates, with exterior sentinels permitted. Enumerate a polynomial number of carry, dyadic-scale and endpoint-offset cases for those consecutive scalar quadratic marks as in the [quadratic run test](binary-quadratic-four-state-product.md#find-maximal-constant-runs-with-prescribed-endpoints). Ends have polynomial lists because first and last nonzero points of a quadratic on an aligned cube differ in at most two bits from the respective extremes. Tests of vanishing on a fixed low interval use zero, one- and two-coordinate samples on its dyadic pieces. Each run case is affine constraints and one shared high quadratic equation. Comparing affine-decoded physical positions uses a choice of most significant differing bit or equality. There are constantly many mark and comparison conditions, leaving affine equations and a constant number of quadratic equations after all choices. Their simultaneous feasibility is polynomial by affine elimination and a constant-size character expansion using quadratic Walsh sums. This is the same bracketing method as the [four-category event search](exact-queue-length-four-state.md#search-consecutive-nonidentity-types), applied here to the primitive marks rather than to recursively defined collisions.

## The case \(C=1\)

Call a site of \(S\) with \(q=1\) a reset. It maps every physical ordinal to \(\{1,2\}\). If two sites consecutive in the whole ordered subspace \(S\) are both resets, their intervening letters are ordinary and preserve \(\{1,2\}\). The second reset has constant value on that middle set, equal to 1 at phase zero and 2 at phase one. The pair therefore synchronizes the entire quotient independently of the entering ordinal.

Find the last such pair contained in the query. In increasing free-bit coordinates of \(S\), a consecutive pair is an increment by one. Split by its carry length. The actual two decoded addresses are affine on each case. Impose \(q=1\) at both, and impose interval bounds using the first differing bit cases. The resulting test uses at most two quadratic equations, so binary search finds the second site of the last synchronizing pair in polynomial time. If \(S\) is empty there are only ordinary letters. If there is no pair within the query, start from its supplied category.

After the second site of the last pair, partition the remaining complete-block index interval into aligned dyadic cubes. On a cube with empty intersection with \(S\), all its letters are ordinary. Otherwise the intersection with \(S\) is itself a dyadic cube in the increasing free-bit coordinates: a physical prefix fixes a corresponding prefix of the free bits, and the pivot bits impose only compatibility with that choice. Its remaining free bits are unconstrained. Any two adjacent points in this intersection are consecutive globally in \(S\). Therefore the restricted quadratic \(q\) has no adjacent ones.

**No adjacent ones bound the polar rank by four.** Write a quadratic as \(q(2y+x)=q_0(y)+x D_0(y)\) with affine \(D_0\) and low bit \(x\). If \(D_0\) is nonconstant, then \(q_0\) is zero on the affine hyperplane \(D_0=0\): otherwise the two positions within that pair would both be one. The polar rank of \(q_0\) is at most two since restriction to a hyperplane lowers rank by at most two. Restoring \(x\) adds at most two. If \(D_0=0\) identically, \(q_0\) is identically zero. If \(D_0=1\) identically, no adjacent ones across the pair boundaries forces \(q_0(y)\ge q_0(y+1)\). A numerically nonincreasing quadratic depends only on its two highest bits: its derivative in the lowest bit has support of size at most one by monotonicity, while a nonzero affine function of at least two other bits has support at least two. Strip lowest bits in turn. This gives polar rank at most two in this case. The bound includes zero- and one-dimensional cubes directly.

Lift this bound from the restriction to \(S\) back to the entire block-index cube, paying at most \(2k\) because \(S\) has codimension at most \(k\). Restore the \(k\) within-block clock bits, paying at most another \(2k\). The original clock polynomial \(J\) on that physical clock cube has polar rank at most \(4+4k\). It therefore satisfies the polynomial-time low-polar-rank compiler's hypothesis. Feed that compiler any raw representative of the entering category, and decode the terminal category for the next cube. All inputs in the category agree on the sequence of boundary categories by the four-category reduction. A polynomial number of aligned cubes suffice, giving the deterministic polynomial bound even if the prefix before the last synchronizing pair ran exponentially long.

## Exact raw states and cuts

The quotient retains the ordered category, so the low-polar procedure on representatives is used only to compute boundary categories. To recover the exact raw endpoint, compute the entering category of the last full block. If it is \(U\), its queue is known. If it is \(C\), use the unique uniform \(V\) representative, since the possible inputs coalesce at the first step. For \(Z\) the full endpoint is the known canonical inactive value. For \(P\), recover its exact entering state from the preceding block, whose entering category was \(C\) or \(Z\); these give explicit full endpoints. If an exact \(Z\) input is needed for a clipped final block, the previous block entered in \(U\), whose input is known. Obtain the constantly many earlier categories by running the category algorithm on the corresponding prefixes. First and partial blocks whose actual raw starting states are supplied are handled directly. Thus the computation returns the exact raw state on each initial dyadic cube, which can be passed to the next cube. The suffix evaluator yields a canonical safe cut by testing the terminal taboo predicate. For payload length at least two the [deep-tail interface](deep-active-tail-synchronization.md) extends it to the full decoder.

Lean checks the coefficient comparison in the canonical-fibre normal form and the synchronizing action of two resets with any ordinary word between them. The polar-rank argument, clock searches, and runtime are proved in the text. [Lean](IndependentExactQueue.lean) · [Axiom audit](independent-exact-queue-audit.log)
