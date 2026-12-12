# Dense forced readout from small circuits at joint degree four

Given a fan-in-two Boolean circuit \(H\) of size \(s\) on \(n\) bits, one can explicitly construct a safe word on sixteen ordered states with exact full rank two and one allowed start and one forbidden finish. Its decoder has joint degree at most four over \(\mathbb F_2\), with \(O(s+1)\) monomials on \(B=\Theta(n+s+1)\) address bits. For each pin input \(x\), at least a \(1/32\) fraction of the nonterminal layer–state addresses in its block are forced to \(H(x)\) in every coherent cut. The probes hold the state fixed, leave most of the subsidiary clock free, and put \(x\) unchanged in the high clock field. Every coherent cut therefore retains any correlation lower bound for \(H\) against a circuit class closed under fixing inputs. The canonical forward cut also has an ordinary Boolean circuit of size \(O(n+s+1)\).

## The clock and two finalizers

Use the [eight-state scan](pure-cubic-eight.md) and the verifier setup of [the sixteen-state compiler](shared-cubic-sixteen.md). For fixed \(x\), propose a full gate trace \(a\) and let \(P_i(x,a)=0\) be its quadratic gate equations, including the final requirement \(H=1\). Put \(Q=\sum_i(r_i+r_0)P_i\) with one reference challenge bit. Both endpoint challenges give zero and \(Q\) vanishes on the entire challenge cube exactly for a passing trace. Let \(F_x\) be the eight-state scan product. It satisfies \(F_x(1)=6\) when \(H=1\) and \(F_x(1)=0\) when \(H=0\), and \(F_x(7)=6\) in both cases. Its reflected scan has product \(I F_x I\), where \(I(y)=7-y\).

Use the raw fields
\[
(x,p,q,f,a,\alpha,\beta,r,u_1,u_0)
\]
in order, with \(g=1+p+q\), \(e=u_0+\alpha+\beta+p\), and \(j=Q+1+u_0+\alpha u_0+\alpha\beta+p\). State bits \((b,A,U,V)\) have decreasing significance. If \(g=0\) the entire letter is identity. If \(g=1,f=0\) use the old eight-state letter in each \(b\)-half with sign \(e\) and scalar \(j\). If \(g=f=1\) use the early or late finalizer depending on \(p\). With \(C=b+A+bA\), its four output bits are
\[
(bA+p(b+A),\, C,\, C,\, j).
\]
The early finalizer, \(p=0\), sends the intervals \(0{:}3,\ 4{:}11,\ 12{:}15\) to \(j,\ 6+j,\ 14+j\). The late finalizer, \(p=1\), sends \(0{:}3,\ 4{:}15\) to \(j,\ 14+j\). Both are ordered, and preserve the class whose scalar they overwrite. The last \(j\) equals \(p\). The difference of their top bits is affine, \(b+A\), so the early/late choice contributes only a quadratic term before the outer selector.

Writing \(L_e(A,W)=AW+e(A+W)\), the jointly quartic decoder is
\[
\begin{aligned}
b'&=b+gf(b+bA+p(b+A)),\\
A'&=(1+g)A+g((1+f)L_e(A,U)+fC),\\
U'&=(1+g)U+g((1+f)L_e(A,V)+fC),\\
V'&=(1+g)V+gj .
\end{aligned}
\]
All terms involving the verifier are in \(gj\), namely the product of one affine bit and \(Q\). Every gate check contributes a constant number of monomials. Expanding the formulas therefore takes \(O(s+1)\) entries, or \(O((s+1)\log(B+2))\) bits using explicit variable indices. The candidate field needs one bit per trace gate, and the challenge field one bit per equation plus the reference bit.

## A hold interval of positive density

The lexicographic order of \((p,q,f)\) gives forward scan, early finalizer, four identity phases, reflected scan, late finalizer. Each phase has the same duration. The early finalizer sends \(0,6,14\) back to themselves at its last slot. Thus the actual start at 1 enters the identity interval at 6 if \(H=1\), and at 0 if \(H=0\). For \(H=0\), the suffix from hypothetical state 6 at any identity address sends it to 7 in the reflection, then to 15 in the late finalizer. For \(H=1\), the actual state 6 instead goes to 1. In the negative case actual state 0 also goes to 1. A block start at 15 becomes 14 before the identity interval, then either 9 or 15 after reflection in the high half, then 15 after its late finalizer.

Each complete block maps into \(\{1,15\}\) and fixes both endpoints of this image. The graph with start 1 and taboo 15 is safe, and its full product rank is exactly two. At state 6 during any of the identity phases, both forcing witnesses are independent of the chosen position within the hold. The probed fraction of nonterminal addresses is exactly \(1/(2\cdot16)\). It is at least \(1/64\) with the terminal included among legal addresses or with a separate terminal indicator in the raw cube. In particular, error at most \(1/256\) on any of these uniform address distributions implies conditional error at most \(1/4\) on the probes.

## Ordinary cut circuit and planar separation

For the forward cut, compute \(H(x)\) and its unique true trace in \(O(s)\) gates. In a scan, a candidate that passes is unique if present. A binary comparison with its trace tells whether the candidate has already been processed. This determines the entering rail of the current candidate. At the first candidate use its actual incoming alias (1 for the forward scan, or \(I(0)\) or \(I(6)\) for the scan inside the reflection) before taking any steps.

Within the current candidate the challenge color is affine in \(r\). For each of the four modes and each offset bit \(v\), store the eight-state product of the full lower \(i\)-bit challenge cube. For the next coefficient \(c_i\), compose the two previous tables at offsets \(v\) and \(v+c_i\), in chronological order. All tables have constant size, so storing all levels takes \(O(s+1)\) gates. To query an arbitrary prefix, scan its challenge bits from high to low. A 1 bit includes the previously computed whole lower table from the 0 branch, then updates the offset for the chosen branch. After the complete challenges, apply the at most three steps of the partial packet. The number of modes and table operations per challenge bit is constant. Reflect the answer in the second scan. During a finalizer, the entered class is already known, and a binary decrement gives the preceding letter's scalar at every noninitial time. The hold and inter-block boundaries have the explicit states in the preceding paragraph. Comparing the resulting state with the query gives the forward cut in \(O(n+s+1)\) gates.

Apply the compiler to the [masked field-product family](field-mask-planar-cuts.md), which has \(N\) pin bits and a Boolean circuit of size \(O(N\log N\log\log N)\). Fix any allowed choice of hold coordinates. Feeding constants for those coordinates into an alleged planar cut circuit preserves planarity, the threshold basis, and the size upper bound even with arbitrary duplication of pin nodes. The field-product theorem applies on every such slice, so averaging gives correlation \(2^{-\Omega(N^{1/9})}\) on the quartic graph's full probe set for planar circuits of size less than \(cN\log^2N\).

In particular there are explicit rank-two sixteen-state graphs at joint degree four whose cuts with uniform address error at most \(1/256\) require planar circuit size \(\Omega(N\log^2N)\), even with arbitrary weighted threshold gates and unrestricted input duplication. Size counts the input nodes as well as the gates. The ordinary exact cut uses \(O(N\log N\log\log N)\) gates. In terms of the displayed address length \(B\), the planar lower bound is at least \(\Omega(B\log B/\log\log B)\), while the ordinary upper bound is \(O(B)\) for the stated encoding. The explicit coefficient list has an additional logarithmic index cost.

The same dense forcing construction works with a bounded fan-in verifier and an existential witness, using its accepting trace in the candidate field. The linear-size ordinary upper bound here uses the deterministic trace of \(H\).

## Verification

Lean checks the bit formulas, order of every letter, both finalizer products, and the forward and backward witnesses throughout a hold, as well as the two-point image of each complete block. The clock layout, ordinary evaluation circuit and transfer of planar correlation are written proofs. [Lean](DenseQuarticWitnessBlock.lean) · [Axiom audit](dense-quartic-witness-block-audit.log)
