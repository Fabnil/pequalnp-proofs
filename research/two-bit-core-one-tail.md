# A quadratic compiler for the top-active two-bit core with one triangular tail bit

Let a binary clock index ordered maps on the full eight-state chain. Write the raw state as \((c,a,z)\), highest bit first. Every output is a multilinear polynomial of joint degree at most two in these and the clock bits. Suppose that only the first output row is active, in the sense that it depends on the next raw bit somewhere. Then exact suffix trajectories are computable in deterministic polynomial time, even with completely unrestricted polar rank in the time-only terms of both lower rows.

The [active-prefix description](contiguous-active-block.md) gives
\[
  c'=g_e(c,a)= ca+(1+e)(c+a)
\]
over \(\mathbb F_2\), for one affine clock sign \(e=e(t)\). Thus \(g_0=\mathrm{OR}\) and \(g_1=\mathrm{AND}\). The other two rows are triangular. In particular \(a'\) does not read \(z\), so that \((c,a)\) is a closed two-bit core. We treat the query word by a dyadic decomposition into full binary clock cubes.

## A high-rank clock cube

Write the update of \(a\) as \(F_{2,t}(c,a)\). All its clock dependence, apart from its constant-in-state quadratic part \(J(t)=F_{2,t}(0,0)\), is given by a constant number of affine clock forms. Include \(e\) in that profile. Let \(b\) be its number of forms. If the polar rank of \(J\) on the current clock cube is larger than \(2b\), its restriction to every realized affine profile is nonconstant. Indeed restricting the polar form to a subspace of codimension at most \(b\) loses at most \(2b\) in rank. Thus both values of the constant offset appear at the same profile.

At two such opposite values the second outputs are complements on every raw input. On a fibre of the first output the second output is nondecreasing in raw order at both clocks. It is therefore constant on that fibre. Since \(g_e(0,0)=0\), there is a bit \(K\) such that
\[
 F_{2,t}(c,a)=J(t)+K g_{e(t)}(c,a).
\]
The bit \(K\) is the coefficient of the monomial \(ca\) on the left and is fixed across all clocks by joint degree two. It follows that after evaluating the first transition of the cube, every later input has
\[
 a(t)=J(t-1)+Kc(t).
\]
At a clock \(t\) with this reconstruction, the first-bit map on \(c\) is either identity or constant \(1+e(t)\). Indeed \(c=1+e(t)\) is fixed and \(c=e(t)\) is sent to \(J(t-1)+K e(t)\). The map is constant exactly when that value differs from \(e(t)\). To obtain \(c(t)\) at a specified layer, find the last constant step after the first cube transition or take the known initial bit if there is none. Its address is found by binary search. For interval existence, split the borrow cases at \(t-1\) and the interval into aligned cubes; the event is a quadratic equation on an affine subspace. Its feasibility is computable by affine elimination and bounded-degree coefficient checking.

## Find the last actual reset of the tail

The derivative of \(z'\) in \(z\) is
\[
 A(t,c,a)=d(t)+\alpha c+\beta a
\]
with \(d\) affine in the clock and \(\alpha,\beta\) constant. Within a fixed core prefix the last row either retains \(z\), when \(A=1\), or overwrites it. A flip would contradict numerical order within that prefix. Distinct retaining core prefixes give distinct upper output prefixes, since retaining prefixes mapping to the same core could use old \(z=1\) at the earlier input and \(z=0\) at the later input, reversing their order.

The core map on the high-rank cube has exactly two fibres, a singleton with raw prefix \((e,e)\) and its complementary three-point fibre. If \(\alpha=\beta=0\), retention at any address would contradict the injection for all four prefixes, so \(A=0\) everywhere. Otherwise, each address has exactly two retaining prefixes and the injection forces one of them to be the singleton. Consequently
\[
 A(t,c,a)=1+\alpha(c+e(t))+\beta(a+e(t)).
\]
After substituting the reconstructed \(a\), write
\[
 A(t)=1+(\alpha+\beta K)c(t)+D(t),\qquad
 D(t)=\beta J(t-1)+(\alpha+\beta)e(t).
\]
If \(\alpha+\beta K=0\), search the quadratic mark \(D(t)=1\) directly. Otherwise, the absence of tail resets throughout tested steps \([L,R]\) is the condition \(c(t)=D(t)\) at every \(t\) in this interval. Find the true \(c(L)\) by the pointwise algorithm. The absence condition is equivalent to
\[
 c(L)=D(L),\qquad
 g_{e(t)}\!\big(D(t),J(t-1)+K D(t)\big)=D(t+1)
 \quad (L\le t<R).
\]
The equivalence follows by direct induction for the one-bit update. To check its local identities, split the carry or borrow cases for \(t+1,t-1\) and split numerical bounds into dyadic cubes. The two shifted addresses are affine on each case. The discrepancies are then polynomials of bounded degree, so a nonzero value can be tested on the affine subspace in polynomial time. This tests for any reset in any interval, hence locates the last reset by binary search. The first transition of a cube is already evaluated directly and excluded from these searches.

If there is a last reset, evaluate \(z'\) at its exact address using the computed core there and a dummy old \(z\), since the reset is independent of it. All later steps retain the resulting value. If there is no reset after the explicitly handled first step, keep the tail value from that step.

## A low-rank clock cube

If the polar rank of \(J\) is at most \(2b\), this quadratic is a function of at most \(2b+1\) affine forms: take a coordinate field for a complement of the polar radical, plus the restriction of the normalized quadratic to the radical, which is linear. Adjoin these forms and the one affine time coefficient of \(A\) to the clock profile. There are constantly many possible labels. Each label determines the exact core update and the tail-reset test at each of the four raw core inputs. It need not give the tail write value.

For each dyadic block summarize its core product and, for each raw core start, the position of the last detected tail reset, with a sentinel for none. These summaries combine under concatenation: run the first core product, inspect the second last-reset entry at the resulting core state, and use the first last-reset entry only when the second has none. The dyadic recursion is memoized by remaining depth and accumulated affine profile, with constantly many states per level. The summaries and their lengths are therefore computed in polynomial time in the clock bit count. Knowing the last reset, evaluate the core product up to that point with the same recursion and use the actual quadratic decoder for its tail write. If there is no reset, the tail stays equal to its supplied initial value.

Combining the cubes in order evaluates every suffix endpoint. In particular a polynomial-time terminal taboo test yields the usual suffix-safe cut for a safe instance. The proof uses the existing [retaining-prefix injection and one-bit template equivalence](OrderedRetainingBlock.lean); the high-rank normal form and the decoder algorithm above are proved in text.

[Lean](TwoBitTailRetention.lean) checks the forced bias of the retaining test, the reconstructed one-bit mode update, and the simplified tail-retention formula. [Axiom audit](two-bit-tail-retention-audit.log)

The [canonical core tail theorem](canonical-core-tail-lifting.md) extends this to an arbitrary triangular tail.
