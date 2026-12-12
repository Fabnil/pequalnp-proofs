# Consecutive quadratic-clock events with a constant affine profile

Let a binary clock label address \(x\) by an affine vector \(L(x)\) of \(d\) bits and one quadratic bit \(Q(x)\) over \(\mathbb F_2\). An event type is a specified predicate of the two labels at consecutive addresses. For fixed \(d\), one can test in deterministic polynomial time whether two consecutive events have prescribed types and binary endpoint bounds. The horizon, bounds and clock description are binary. Further polynomial-time tests of the endpoint types are allowed. In particular, arbitrary ordered letters of rank at most three given by such clock labels, with polynomial-time evaluable maps and listable images, have a polynomial-time exact interval-product evaluator. The images may change at every step.

The earlier [full-cube motif avoidance algorithm](parametric-long-motif-avoidance.md) gives a symbolic result. For an affine parameter \(H\), let a full lower cube have profile \(D(H)+L_0(u)\) and colour
\[
 Q_H(u)=c(H)+C(H)\cdot u+Q_0(u).
\]
Its avoiding parameters are the union of an explicit polynomial list of systems of affine equations and at most one equation with the homogeneous quadratic part of \(c(H)\). This is the output of the first-active-case enumeration. We use it for the variable gaps that occur in ordered products.

## Sparse extremal addresses

Index the first event by its earlier address \(s\) and the second by its later address \(t\). The intervening pairs are exactly the adjacent pairs internal to the half-open slot interval \([s+1,t)\). For bounded \(t-s\) test all pairs directly by a bounded-shift carry partition and quadratic clock tests.

Otherwise choose a dyadic scale \(D\) with \(2D\le t-s-1<4D\). The endpoint bins and intermediate bins have bounded displacements. Enumerate them. Use the high index \(H\) of the left bin as a variable and split into carry cases for the needed bin-index shifts, including any adjacent bins. The free high bits are copied into all shifted addresses in the same positions. Also split by the binary query bounds, fixing the corresponding high prefix bits.

The earlier endpoint \(s\) is the last earlier-indexed event in its bin, and \(t\) the first later-indexed event in its bin. A pair crossing out of the left bin has \(s\) at its final position. A pair crossing into the right bin has \(t\) at its first. For an internal pair choose its carry bit \(i\). Its two low slots are
\[
 (v,0,1^i), \qquad (v,1,0^i)
\]
on unchanged higher low coordinates \(v\). Fix the two affine profiles and the two quadratic bits of the pair. For a fixed actual high bin index, the profile equations impose at most \(d\) independent constraints on \(v\) because their linear parts agree. The quadratic difference imposes at most one more: the change of address is fixed on the carry case, so the difference is affine.

Use lowest-pivot affine elimination. The free bits appear in the same order as the corresponding raw coordinate tuple: each pivot is lower than the free bits on which it depends. The first occurrence of the specified quadratic value has at most two ones among the free coordinates. Indeed restrict its zero coordinates to zero. If its support were larger than two, a nonzero degree-two polynomial would take the desired value at a support of at most two, giving an earlier point. Complement coordinates for the last-point bound. Thus \(s\) has at most \(d+4\) low zeros: at most \(d+1\) pivot bits, two free zeros, and the zero at the carry. By the same argument on the right side of the carry, \(t\) has at most \(d+4\) low ones. The boundary-crossing pairs obey these bounds immediately. The arguments use extremality among pairs with the endpoint's own profiles, colour bits and carry. Since the other endpoint is at least two bins away on this scale, extremality towards the gap holds even when the original query clips an endpoint bin.

## Avoid intermediate events in full cubes

Enumerate the low endpoint tuples of these weights. There are \(N^{O(d+1)}\) candidates including the binary address length in \(N\). Fixing them fixes the low fragments of the gap. The strict suffix after \(s\) in its bin has at most \(d+4\) aligned dyadic cubes, one for each zero digit of its low part. The strict prefix before \(t\) in its bin has at most \(d+4\) cubes, one per low one. The intermediate full bins add constantly many cubes. Thus \([s+1,t)\) is an ordered concatenation of \(O(d+1)\) full aligned cubes with fixed low offsets. [Lean](BinaryPrefixCover.lean) checks the prefix cover and its exact number of pieces for equal-length bit lists. Complementing the bits gives the suffix statement.

Apply the symbolic full-cube algorithm to each, using all event-label pairs as forbidden motifs of length two. This gives a polynomial list of branch systems per piece. Include the adjacent pairs straddling a boundary separately. There are \(O(d+1)\) such pairs, and one can enumerate their two labels and check that they are unmarked.

Choose one branch per piece and prescribe the labels for the two endpoint events. All constraints have at most one common homogeneous high quadratic part. Each shifted bin and dyadic piece copies the same free high coordinates, so differences of fixed bits change only the linear and constant terms of its high-clock evaluations. Each quadratic equation produced by the full-cube algorithm has the pure high part of that piece's clock polynomial. Subtract a reference equation and use affine elimination and one quadratic test. Restrict \(H\) to the numerical endpoint bounds, splitting into aligned cubes if needed. Reject any endpoints whose pairs are outside the legal query. This exactly checks both endpoint types and every pair in the intervening gap.

The running time is \(2^{O(d^2)}N^{O(d+1)}\) with explicit local predicates, using \(2^{O(d)}N^{O(1)}\) branches per piece. For \(d=O(\log N)\) the bound is quasipolynomial. In that case the individual endpoint lists can actually be enumerated in polynomial time by enumerating the profiles, carry and quadratic bits, then only the two free-bit deviations in each affine coset. The \(O(d+1)\) pieces still have to be treated jointly.

## Ordered products of rank at most three

Evaluate the first raw letter. Encode its output by its ordinal in its sorted image, padded to three slots with copies of its maximum. The ordinal map between two consecutive letters sends each slot of the first image through the second letter and encodes its resulting point by the least slot in the second image. These width-three bridge tables are nondecreasing and depend only on the two clock labels. The only rank-three bridge is the identity, and the other bridges are events.

Find the last rank-one bridge by local search and start from its known output. If none exists, keep the actual ordinal after the first letter. Remaining nonidentity bridges have rank two. For consecutive such bridges the intervening maps are identities. The later bridge either merges the two-point image of the first or preserves its two ordinals. Apply the gap procedure to search for a pair causing a merge, and binary search for the last such pair. Its written ordinal persists in all later event images. If there is no merge use the actual ordinal at the first event, or after the first letter if there are no events. Decode in the final raw image. Empty and single-letter intervals are direct.

This gives the algorithm for every realized physical letter of rank at most three. It permits both quadratic alternatives to have rank three, with distinct maps and varying images. The extremal polynomial argument and complexity bounds are textual. The [joint-quadratic application](sixteen-state-joint-quadratic.md) gives a polynomial-time compiler for the full sixteen-state physical model. [Lean axiom audit](binary-prefix-cover-audit.log)
