# A polynomial compiler for one fresh high bit at joint degree two

Let each transition on \(s+1\) numerically ordered state bits \((a,y)\) have the form \((a,y)\mapsto(\tau(t),\Phi(a,y))\), where \(a\) is the most significant bit. Suppose \(\Phi\) is fixed and ordered and its output bits have degree at most two over \(\mathbb F_2\). Suppose \(\tau\) has bounded degree in the clock bits. Suffix trajectories and suffix-safe cuts are computable in deterministic polynomial time, even at exponential width and horizon, with no rank promise. The decoders can be supplied as evaluation oracles under these promises. The theorem treats the fixed upper-map case.

Two or more fresh high bits give a short forgetting bound. One high bit allows exponential inverse orbits. The property which gives a compiler here is that inverse thresholds follow affine dynamics while their valuation is fixed. [High-prefix forgetting](fresh-high-offset.md) · [Exponential affine feedback example and clock algorithm](quadratic-inverse-lfsr.md)

## Invert a threshold

Let \(N=2^s\). Reverse the computation of the predicate “terminal persistent value is at least \(z\).” Thresholds zero and \(N\) are constant. Otherwise write \(d=v_2(z)\), \(r=s-d\) and \(z/2^d=2m+1\). The highest \(r\) output bits of \(\Phi\) ignore the lowest \(d\) raw input bits: the ordered rectangular influence inequality at degree two gives \(i\ge(s+1)-r-1=d\) for any influential raw index \(i\), counted from the least significant bit. Further projection onto the highest \(r-1\) output bits ignores one more input bit. Thus the scaled map on the remaining \(r+1\) input bits \((p,x)\) has the form
\[
(p,x)\longmapsto\bigl(G(p),A(p)x+B(p)\bigr),
\]
where \(x\) is the least significant remaining bit and \(A\) is affine. The coefficient \(A(p)\) is the XOR of the projected last output at \(x=0,1\). Its affine coefficients are recovered by these tests at zero and all unit vectors of \(p\). [Rectangular influence bound](ordered-rectangular-influence.md)

If \(A=0\), take the actual high bit and binary search the monotone map on its persistent slice for the least \(y\) with \(\Phi(a,y)\ge z\). Endpoints where all or none of the slice satisfies the test give constant pullbacks. A nonconstant pullback has minimum divisible by \(2^{d+1}\), because the projected decoder now ignores \(x\) as well. Its valuation therefore strictly increases.

Suppose \(A\ne0\). At a prefix \(p\) with \(A(p)=1\), order in \(x\) forces the outputs of the last projected bit to be zero then one. Two such prefixes cannot belong to the same fibre of \(G\): the earlier prefix ending in one precedes the later prefix ending in zero. The support of a nonzero affine function on \(r\) bits has size at least \(2^{r-1}\), and \(G\) has at most \(2^{r-1}\) outputs. Thus \(A\) is nonconstant, its support is an affine hyperplane, and \(G\) restricts to the ordered bijection from that hyperplane to the numerical chain on \(r-1\) bits.

The least raw input reaching the scaled threshold \(2m+1\) is \((p,1)\) at the unique active prefix with \(G(p)=m\). Earlier prefixes in the same fibre must output low bit zero by order. The numeric enumeration of the hyperplane \(A(p)=1\) is affine. Solve its equation for the least significant bit with nonzero coefficient and insert that bit as an affine function of the higher bits. The insertion preserves order on the free bits: a most significant difference above the pivot is unaffected, and a difference below the pivot leaves its value unchanged. Thus \(p=E(m)\) for the explicit affine embedding \(E\).

The highest bit of \(p\) is the expected fresh bit. A smaller actual bit makes the pullback empty, and a larger one makes it universal. For a matching fresh bit the inverse persists at valuation \(d\), with new payload the remaining \(r-1\) bits of \(p\). Both the expected bit and the payload update are affine in \(m\).

## Follow the inverse clock without expanding the path

At most \(s\) direct steps with \(A=0\) are needed, since they raise valuation unless they yield a constant. At the first active valuation, while the fresh bits match, the valuation stays fixed. Compute the hypothetical affine payloads by matrix powering. Compare the linear output of the hypothetical affine recurrence with the actual \(\tau\) stream and find the first mismatch by the weighted span test for affine feedback. That algorithm reads reverse-distance bits, uses powers of the affine recurrence matrix, and uses a single borrow bit to form the corresponding forward clock address for the bounded-degree monomial features of \(\tau\). Coefficients of a bounded-degree \(\tau\) oracle are recovered from its values on supports of weight at most the degree. [Weighted mismatch algorithm](quadratic-inverse-lfsr.md)

The sign of a first mismatch gives a constant pullback. If no mismatch occurs, compute the final inverse payload by powering. Treat the first forward transition of the queried suffix directly using its supplied high bit, since only later high bits are supplied by the preceding \(\tau\) values. Binary search on terminal thresholds recovers the exact final persistent value. The final high bit for a nonempty suffix is the last \(\tau\) value; the zero-length suffix returns its input state. Evaluation of the terminal forbidden predicate gives the suffix-safe cut.

The general result here is proved in text. The earlier Lean file checks the threshold calculation for its explicit affine-feedback example.
