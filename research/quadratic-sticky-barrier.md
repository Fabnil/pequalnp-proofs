# A quadratic parity constraint for a sticky ordered flag

Represent a state on a 16-element chain by four bits \(B,G,U,V\), most significant first. Let \(f\) be a nondecreasing map. Suppose its three highest output bits are \(B',G',U'\), where \(B'=B\lor G\) or \(B'=B\land G\), and both \(G'\) and \(U'\) have state degree at most two over \(\mathbb F_2\). Then the quadratic coefficient of \(UV\) in \(U'\) is zero. The fourth output bit is unrestricted.

## Proof

Fixing \((B,G)\) makes the four \((U,V)\) inputs run through one consecutive block. The \(UV\) coefficient of a quadratic output bit equals the parity of its four values in such a block, independent of the fixed \((B,G)\). This follows by cancelling each constant and linear term in that restriction.

If \(B'=B\lor G\), the three consecutive blocks with \((B,G)=01,10,11\) share \(B'=1\). If \(B'=B\land G\), use the three consecutive blocks \(00,01,10\) sharing \(B'=0\). In either case, the next two output bits give a nondecreasing sequence \(2G'+U'\) of twelve values in \([0,3]\), since projecting an ordered output onto its highest three bits preserves order.

If the \(UV\) coefficient of \(U'\) is one, the lower bit of this sequence has odd parity on each of the three blocks of four. Each block therefore contains a strict increase. The whole sequence has at most three units of increase, so the three blocks must run exactly from \(0\) to \(1\), from \(1\) to \(2\), and from \(2\) to \(3\). The upper bit \(G'\) is constant on the first block and thus has even parity there. On the middle block it is the complement of \(U'\), so it has odd parity. This contradicts agreement of the \(UV\) coefficient of \(G'\) across the blocks.

The elementary parity argument is checked in Lean. [Lean](QuadraticStickyBarrier.lean) · [Axiom audit](quadratic-sticky-barrier-audit.log)

## Application to a direct cubic shared scan

A known cubic verifier scan uses three low bits \(G,U,V\) and a Boolean phase bit \(\alpha\). The exact clock-dependent \(UV\) coefficient of its middle output \(U'\) is \(1+\alpha\). Consider extending it to four state bits with an added most significant bit \(B\). Suppose on a full scan clock fibre this remains the \(UV\) coefficient of \(U'\) when \(B=0\). In a proposed flag-transfer or absorbing phase assume the highest output must be \(B\land G\) or \(B\lor G\) on every raw state, and the phase still ranges over the entire \(\alpha\) cube.

Joint degree at most three implies that the \(UV\) coefficient is affine in all clock bits and \(B,G\). Its nonzero \(\alpha\)-slope on the scan fibre is therefore the same on the absorbing fibre. The state-cubic part also cannot vary with clock. If \(G'\) and \(U'\) have state degree at most two on the scan fibre, the parity lemma applies to every absorbing letter and forces the \(UV\) coefficient identically zero there. This is impossible. Equivalently, this obstructs an extension that keeps the exact quadratic state scan formula on a full clock fibre and implements the sticky or two-track merge using a new outer phase.

A simpler degree obstruction applies directly to a single sticky output. If \(B'\) is \(B\) except on a codimension-\(k\) clock subcube, where it is \(B\lor G\), then \(B'-B\) is the subcube indicator times \((1+B)G\) over \(\mathbb F_2\). The two factors have disjoint variables, so the exact joint degree is \(k+2\). The parity constraint treats the remaining case where a wider phase selection fits within the nominal degree budget. The argument concerns this specified embedding and does not exclude a different fixed-width cubic construction.
