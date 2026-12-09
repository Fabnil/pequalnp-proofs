# Rank defect bounds parity correlation for nonexpansive transitions

Let \(F_{t,x}\) be any finite sequence of nondecreasing self-maps of the integer chain \([0,M-1]\), indexed by an \(N\)-bit input \(x\). Every adjacent image gap is at most one. For each layer and source state, a deterministic decision tree of depth at most \(B\ge1\) computes the next state. Tree shapes and queried coordinates may depend on the source state and layer, and the same variable can be read arbitrarily often. Assume the full product has rank at least \(M-h\) on every input, with \(M\ge 2h+1\). Fix any initial state and any Boolean readout of the final state.

Put \(D=4B^3h\), or take \(D=2h\) for unary queries. The total influence of the readout is at most
\[
D+2h(D+2B).
\]
Its absolute parity correlation on uniform inputs is therefore at most \(\min\{1,[D+2h(D+2B)]/N\}\). For fixed \(B\), a fixed positive parity advantage requires \(h=\Omega_B(\sqrt N)\). For a safe ordered cut, apply the same bound to a fixed probe via its suffix trajectory and the terminal forbidden mask. Every suffix inherits the rank promise from the full product. The bound holds for arbitrary query repetition and arbitrary finite horizon.

## Spend rank only on deviations from an anchor

For every prefix and input, let \(I_t(x)=[l_t(x),u_t(x)]\) be the image at time \(t\) of the entire chain. Adjacent gaps at most one make this image an interval, and rank at least \(M-h\) means it contains the whole common interval \([h,M-1-h]\). Fix an anchor \(a\) there. For a trajectory \(s_t(x)\) starting at \(q\), set
\[
c_t(x)=F_{t,x}(a)-a,\qquad
A_t(x)=\sum_{u<t}c_u(x),\qquad
E_t(x)=s_t(x)-q-A_t(x).
\]
Both \(s_t\) and \(a\) are in \(I_t\). The absolute difference between their two displacements is the number of collapsed adjacent edges between them. Each collapsed edge spends one unit of rank loss for the transition restricted to \(I_t\). These losses telescope over the word, giving
\[
\sum_t |E_{t+1}(x)-E_t(x)|\le h.
\]
For the trajectory starting at \(0\), the same formula reads \(l_t=A_t+E_t^{(0)}\), with \(0\le l_t\le h\). Its increments of \(E_t^{(0)}\) are nonnegative, since \(l_t\le a\) and the displacement function is nonincreasing in the state. Thus \(0\le E_t^{(0)}\le h\) and \(A_t\in[-h,h]\) for every input, even though it can sum arbitrarily many terms. [Drift and bounded integer scores](shared-cut-motion-obstruction.md#evaluating-bounded-integer-scores)

Every \(c_t\), and hence each \(A_t\), has multilinear degree at most \(B\). The bounded integer score lemma gives a decision tree of depth \(D=4B^3h\) for \(A_t\). The lemma bounds the number of disjoint sensitive blocks of each sign by \(2hB^2\): independently apply those changes with a common probability \(p\); the expected score is a polynomial of degree at most \(B\) in \(p\), ranges in \([-h,h]\), and its derivative at zero has absolute value at least the number of blocks. Markov's polynomial inequality gives the bound. Querying the variables of a maximal monomial at each step uses disjoint sensitive blocks along any evaluation path, and costs at most \(B\) per block. In the unary case \(A_t\) is affine with integer coefficients. Its range length equals the sum of their absolute values, so it depends on at most \(2h\) coordinates. [Degree and decision-tree evaluation](shared-cut-motion-obstruction.md#evaluating-bounded-integer-scores)

## Charge a changed correction to its first divergent layer

For each input, record information at each layer where \(E_{t+1}\ne E_t\). Record the at most \(D\) bits that certify the value of \(A_t\), and the at most \(2B\) bits on the two query paths for the moves from \(s_t\) and from \(a\). An input records at most \(h(D+2B)\) coordinates, since each nonzero correction spends at least one unit of rank.

For a cube edge \(x,y\) with \(E_T(x)\ne E_T(y)\), use the first layer where the corrections diverge. At this layer select an endpoint with a nonzero correction update. If the flipped coordinate were absent from that endpoint's record, the two anchor sums at the layer would agree. The preceding corrections agree by the choice of layer, so the two source states would also agree. The two decision paths would then give the same next states from source and anchor, contradicting divergence. Assign the edge to the selected endpoint. Each endpoint receives at most one edge per recorded coordinate, and total influence counts each edge at both endpoints. Hence the influence of \(E_T\) is at most \(2h(D+2B)\).

The sum \(q+A_T+E_T\) can change only where \(A_T\) or \(E_T\) changes. The decision tree for \(A_T\) bounds its total influence by \(D\), since every sensitive coordinate is queried on its path. Applying a terminal readout only removes changed edges. Pairing inputs that differ in one raw bit bounds absolute parity correlation by that bit's influence. Averaging this inequality over the \(N\) raw bits proves the stated bound.

The adjacent-gap-one assumption gives the common anchor and the edge count inside each prefix image. With gaps of size two an image can skip chain points, and its rank loss no longer measures this correction. [Exact parity construction with gaps of size two](ordered-parity-read-twice.md)

Lean checks first-divergence coverage and the finite influence count. The rank and local degree arguments are given above. [Lean](CorrectionInfluence.lean) · [Axiom audit](correction-influence-audit.log)
