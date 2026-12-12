# A joint-quadratic ordered processor for binary alternation

There is a 16-state ordered processor that recognizes whether a stream of quadratic clock bits alternates. A bit supplied by any quadratic polynomial appears only as a constant offset in one output row. Both state maps are nondecreasing on the full numerical chain, with a common quadratic part.

For \(b\in\{0,1\}\), use
\[
 f_b(x)=8b+\min(\max(x-4,0),7).
\]
Writing the state bits in decreasing order as \((a,u,v,w)\), its output bits are
\[
 (b,\ a,\ au+(a+u)v,\ au+(a+u)w)
\]
over \(\mathbb F_2\). Indeed if \(a=u=0\) the low three bits are zero, if \(a=0,u=1\) they give \(v,w\) with zero above, if \(a=1,u=0\) they give \(4+(2v+w)\), and if \(a=u=1\) they give seven. The numerical clamp is nondecreasing, and adding \(8b\) preserves order. All output rows have joint degree at most two if \(b\) is a quadratic clock polynomial. Preserved input bits can also occur jointly in that polynomial, since the local transition is ordered separately in each fixed high input block.

The live states are 5 and 9. Starting from 5 the expected bit is one, and starting from 9 the expected bit is zero:
\[
 f_1(5)=9,\qquad f_0(9)=5.
\]
The other two moves are \(f_0(5)=1\) and \(f_1(9)=13\). The set
\[
 D=\{0,1,3,4,7,8,11,12,13,15\}
\]
is closed under both maps and contains both wrong outcomes. Therefore a word leaves the chosen live state in \(\{5,9\}\) exactly if it follows the expected alternation. The processor uses interleaved live and rejecting states. In particular its two maps differ only by the XOR of the highest output bit.

## Carry-dependent adjacent tests

Let \(a\) now denote a separate fixed candidate field, and let \(r\) be a lower binary challenge field enumerated in numerical order with least-significant bit indexed by zero. Given arbitrary affine forms \(L_i(a)\), choose \(M_0=L_0\) and \(M_i=L_i+L_{i-1}\) for \(i>0\). The quadratic color
\[
 Q(a,r)=\sum_i r_i M_i(a)
\]
has adjacent difference \(L_i(a)\) whenever the change from \(r\) to \(r+1\) carries at position \(i\). This is because exactly bits \(0,\ldots,i\) flip, and the sum of their coefficients telescopes. Here the first mark is zero, so start the processor at state 9. It checks all such unary differences in a single ordered stream.

One stream of binary alternation on a full challenge cube still tests affine derivative constraints, together with the possible single quadratic equation for the starting color. In particular it does not by itself implement a disjunction of two different affine carry tests. Such disjunctions would suffice for an NP reduction: the relation \(z=xy\) is expressed by
\[
 (\neg z\lor x)\ \land\ (\neg z\lor y)\ \land\
 ((x\oplus y)\lor\neg(z\oplus x)).
\]
Two channels of quadratic marks can present these two-literal carry tests, but a corresponding monotone processor for their disjunction and the necessary block aggregation remain open.

Lean checks the exact bit formulas, monotonicity, the live transitions and closure of the rejecting set. [Lean](AlternatingQuadratic.lean) · [Axiom audit](alternating-quadratic-audit.log)
