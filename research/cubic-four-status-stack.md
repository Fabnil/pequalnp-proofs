# A four-status quantifier stack cannot use a cubic clock square

One direct way to evaluate \(\exists u\;\forall v\;\exists w\,R(x,u,v,w)\) is to run the [eight-state existential scan](./pure-cubic-eight.md) on \(w\) and keep a status above it. Use four increasing high codes \(F<N<P<T\) for failed, ready, pending, and accepted. Within one \(u\)-block, failure of any inner scan moves \(P\) to \(F\). The flush after all \(v\)-values maps \(F\) to \(N\) and \(P\) to \(T\). It fixes \(N,T\), so repeating it through an entire binary clock subcube does not accept a rejected candidate. The first scan of the next candidate moves \(N\) to \(P\). This would reuse one chain and could take the entire external input in the clock.

The following result precludes the indicated high-status interface at joint degree three, for **every physical width**. It allows arbitrary outputs in the three low rows, arbitrary auxiliary high codes between the four live codes, and arbitrary behavior off the given live inputs. It needs order on the full numerical chain. It only addresses four letters on a single affine two-bit clock face.

## The interface

Write each raw state as \(8q+r\) with \(0\le r<8\), and denote its high-output code by \(q'\). Use four slots on a clock face in order \(S,M,J,K\), at face coordinates \((Z,\gamma)=(0,0),(0,1),(1,0),(1,1)\). Fix all other clock coordinates. The scan \(S\) keeps pending \(P\) for every low input, and \(M\) reads the inner endpoint codes zero and six. For the reset and repeatable-latch inputs use \(a=4\). The complete list of high requirements is

| Slot | High-code requirements |
|---|---|
| \(S\) | \(F\to F,\ N\to P,\ T\to T\) at \(r=a\), and \(P\to P\) for every \(r\) |
| \(M\) | \(F\to F,\ T\to T\) at \(r=a\), and \(P\to F\) at \(r=0\), \(P\to P\) at \(r=a,6\) |
| \(J\) | \(F,N,P,T\) fixed at \(r=a\) |
| \(K\) | \(F,N\to N\), \(P,T\to T\) at \(r=a\) |

The alias \(a=4\) is significant. A latch can return the low pair of upper bits \(10\), giving low raw states 4 and 5 during a repeated latch. Both have the same most significant low bit as the passing code 6. The last scalar of an ordinary aligned block is zero, so the next existential scan can start at 4, which its preparation treats as neutral. An alias below four would support a much simpler obstruction that does not rely on the other slots.

## Localization by ordered bit influence

In a spatially cubic ordered map, input bit \(j\) cannot affect an output row more than two positions above it. To see this, take the highest affected row \(k\) for this bit. After fixing lower bits below \(j\), its derivative on upper input prefixes is a nonzero polynomial of degree at most two for some fixing. Its support has density at least one quarter, by restricting outside a maximal monomial. Each active prefix gives a pair with the same output above \(k\) and pivot row zero then one. The prefixes above \(k\) at successive active pairs must strictly increase. Thus \(2^{d-j-1}\le 4\cdot 2^{d-k-1}\) on a \(d\)-bit chain, giving \(k-j\le2\).

In \(M\), the two inputs \((P,0)\) and \((P,6)\) differ only in raw bits one and two. Outputs above row four cannot see either difference. Thus \(F,P\), and therefore \(N\), lie in one aligned block of four high codes. Since \(F<N<P\), the second least significant high bit differs between \(F,P\). If \(a=2\), then \((P,0)\) and \((P,2)\) differ only in raw bit one, while their high outputs must again be \(F,P\). This would move raw bit one up to row four, a contradiction. For alias four there is no contradiction at this step because \((P,4)\) differs from \((P,0)\) in raw bit two.

In \(K\), the inputs \((F,4)\) and \((P,4)\) differ only in raw bits three and four. Outputs above row six cannot distinguish those inputs. Their high codes \(N,T\) are therefore in one aligned block of sixteen. As \(F,N,P\) already share an aligned block of four, all live codes lie in the same sixteen-code block.

Pin the input prefix above this sixteen-code block and use the local \(q\in[0,15]\). In every slot, the two inputs \((F,4)\) and \((T,4)\) have high outputs in the same sixteen-code block. Between these inputs, order forces the entire high-output prefix above the block to stay fixed. Dropping those input and output prefixes preserves the clock degree and leaves the order constraints on this interval intact. If the original register has fewer than four high bits, use virtual leading zeros on the interval instead.

## An exact finite reduction

First drop the lowest bit of \(q'\). The remaining output rows are at least four, so they ignore the lowest two raw input bits. The entire finite instance now has seven input bits \((q,A,\gamma,Z)\), where \(q\) has four bits and \(A\) is the highest bit of \(r\). It has three output bits. Its monotonicity on each phase is required only from \((F,1)\) to \((T,1)\) in the numerical order of \((q,A)\). Its prescribed outputs are those in the table divided by two. The three output coordinates, in increasing significance, ignore respectively the first zero, one, and two input bits by the ordered influence bound. Every coordinate has degree at most three.

There are 100 choices of \((F,N,P,T)\) satisfying the aligned-four condition. The exact finite check eliminates 93. The seven residual placements are
\[
(0,1,3,6),\ (1,2,3,6),\ (1,2,3,7),\ (4,5,7,10),\ (8,9,11,14),\ (9,10,11,14),\ (9,10,11,15).
\]
The weaker projection really is satisfiable on those seven placements. Retain the lowest bit of \(q'\) for them. The high output can now read the two high bits \(A,B\) of \(r\) but still ignores its lowest bit, which lies three rows below the lowest retained output. The lowest-to-highest output rows again ignore respectively zero, one, two and three input bits in the packed order. Check each phase on the interval from \((F,2)\) to \((T,2)\) with the two-bit raw suffix \((A,B)\). The last three placements reduce to the first three by pinning the leading bit of the high codes and removing the common leading bit of their outputs. The remaining four finite instances are all unsatisfiable.

The finite encoding uses the unique multilinear coefficients of each output row. It retains the degree-three masks consistent with the per-row influence bound, compares consecutive output values in the prescribed interval, and enforces the prescribed values. Values between two equal prescribed outputs are equal by order. The Lean bit-vector check uses the equivalent Boolean Möbius transform on packed truth tables, clearing all forbidden coefficient positions. It proves unsatisfiability for the 93 projected cases and four full-status cases. The finite Lean proof uses the native execution of Lean's verified LRAT checker through `bv_decide`. The analytic reduction from arbitrary physical width is proved above. [Lean finite check](./QuantifierStackCertificate.lean) · [Lean generator](./generate-stack-lean.py) · [Audit](./quantifier-stack-certificate-audit.log) · [Independent SMT replay](./check-local-quantifier-stack.py) · [Replay output](./quantifier-stack-local-replay.log)

This closes a natural way to reuse the same high codes for an alternating quantifier stack without a gated outer latch. It leaves open moving high codes, a flush that stages the ready code across several non-idempotent letters, and clock schedules whose sampled scan, latch and flush addresses do not form one affine face.
