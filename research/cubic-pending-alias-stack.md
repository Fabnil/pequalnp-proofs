# A pending-band alias cannot implement this cubic quantifier flush

Consider a scan for \(\exists X\,\forall Y\,\exists Z\,V(X,Y,Z)\) using the [eight-state existential scan](./pure-cubic-eight.md) on the last quantifier. Instead of separate failed, ready, pending and accepted high codes, use just three high codes \(F<P<T\). A failed candidate reaches \(F\). The flush sends it to a ready alias of \(P\) with a lower scratch bit zero. A pending candidate has that scratch bit one. Its flush promotes to \(T\). Repeating the flush would preserve the ready alias and the accepted code. This would avoid the separate high ready code in the [four-status interface](./cubic-four-status-stack.md).

The following result excludes this interface at joint degree three for every physical width. It retains only one bit of the scratch output and only four sampled addresses. Allowing arbitrary lower outputs and unused high codes does not change the obstruction. The sampled addresses must form one affine clock square.

## Exact sampled constraints

Write each raw state as \((q,A,B,C)\) in descending significance, where the high word is \(q\) and the scratch is three bits. Let \(q',A'\) be the two parts of the projected output. In the table, scratch codes refer to the numeric value of \((A,B,C)\). All listed requirements use \(C=0\). The notation \(q\to q'\) only specifies the high word, and any unlisted output is free.

| Clock corner | Required outputs |
| --- | --- |
| Scan \((0,0)\) | \(F\to F,\ P\to P,\ T\to T\) on all sampled scratch inputs. At \(P\), \(A'=AB\). |
| Inner latch \((0,1)\) | \(F\to F,\ T\to T\) on all sampled scratch inputs. At \(P\), scratch zero goes to \(F\), and scratch four and six go to \(P\) with \(A'=1\). |
| First flush \((1,0)\) | All sampled inputs at \(F\) go to \(P\) with \(A'=0\), and all at \(T\) retain \(T\). At \(P\), scratch zero stays in \(P\) with \(A'=0\), and scratch four goes to \(T\). |
| Repeated flush \((1,1)\) | All sampled inputs at \(F\) go to \(P\) with \(A'=0\), and all at \(T\) retain \(T\). At \(P\), scratch zero stays in \(P\) with \(A'=0\). |

The scan row \(AB\) is the upper scratch output of the ordinary eight-state letter at mode \(e=0\). From input scratch zero or four, its full inner product ends at scratch zero when no valid \(Z\) exists and at six when one exists. The latch restores the passing scratch's top bit to one using the alias four. The finalizer would then distinguish an initialized pending code from a failed candidate that has already been reset into the same high band. This uses an explicit scratch state for readiness in place of a fourth high status.

## Localization and finite certificate

An ordered cubic output row \(i\) ignores raw input bits below \(i-2\), by the [rectangular influence bound](./ordered-rectangular-influence.md). In the inner latch, input scratches zero and four at pending \(P\) differ only in raw bit \(A\), at position two. Their outputs \(F,P\) must agree above raw output row four. In the first flush the same input pair yields \(P,T\), which must also agree above row four. Thus \(F,P,T\) are in one aligned four-code block of high words.

Restrict the raw prefix above that block and hold \(C=0\). The four clock corners keep the output prefix above the block fixed on the interval from \((F,0)\) to \((T,6)\), because the prescribed high outputs at both ends have that common prefix. Drop this common output prefix and the two lowest scratch output bits. Order on the retained interval gives a nondecreasing three-bit output \((q'_1,q'_0,A')\). The remaining raw input bits are \((q_1,q_0,A,B)\). The top output \(q'_1\) ignores \(B\), again by the ordered influence bound. This reduction uses the degree restriction on the entire raw chain and requires order only on the indicated interval of the retained slice.

There are four increasing triples in the aligned block. For each clock corner, enumerate all admissible ordered tables on the retained interval. The enumeration imposes equality of the top row for each pair differing only in \(B\). The Boolean Möbius transform recovers the coefficients of each bit of each table. A table is rejected if a spatial monomial has degree four. The remaining tables are recorded by their homogeneous cubic and quadratic parts. Joint degree three means that all four spatial cubic parts are equal and the four quadratic parts sum to zero. Thus the possible pairs of phase signatures from opposite clock corners must intersect after recording their common cubic part and the sum of their quadratic parts.

Lean proves that the table enumeration contains every admissible table and that an empty signature join excludes compatible phase tables. The four concrete joins are checked by kernel reduction and are empty. Three placements are excluded by the two high rows alone. The placement \((0,1,3)\) uses the additional scratch row. [Kernel certificate](./AliasStackKernelCertificate.lean) · [Kernel audit](./alias-stack-kernel-audit.log)

The scratch requirement is necessary for this conclusion. With \((F,P,T)=(0,1,3)\), the two high output rows alone admit the following ordered jointly cubic tables in increasing \((q_1,q_0,A,B)\) order.

| Corner | High output table |
| --- | --- |
| Scan | `0000111111333333` |
| Inner latch | `0000001111223333` |
| First flush | `1111113333333333` |
| Repeated flush | `1111112222333333` |

Lean verifies the high-only example by kernel reduction. The earlier independent check used `bv_decide` with native evaluation of Lean's checked LRAT procedure. The proof reducing arbitrary physical width to the finite instances is written above. The result leaves open changed scratch aliases, multi-letter flushes and schedules without the stipulated affine square. [Independent check](./AliasStackCertificate.lean) · [Lean generator](./generate-alias-stack-certificate.py) · [Axiom audit](./alias-stack-audit.log)
