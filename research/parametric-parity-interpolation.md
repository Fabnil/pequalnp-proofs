# Evaluating one resolution tape at a variable layer

Fix a native resolution proof with \(L\) lines. Its axiom of block
\(b\) lies on the prefix side of the cut at \(k\) exactly when
\(b<k\). A variable occurs in the suffix exactly when \(k\) is
at most its last block of occurrence. At a prefix axiom, this
test selects its shared literals. The same test determines
whether a resolution pivot is local to the prefix. The tape
can therefore use \(k\) as an input, while all its clause
and parent wires remain fixed.

To evaluate the resulting critical cut at a word \(X\), let
\(k=|X|\). A common variable of the split at \(k\) is one of the
inputs of layer \(k\). Suppose corresponding coordinates at
different layers can all read the same input \(X_i\). Feed every
such variable from that input and give the unused variables
arbitrary constants. The interpolation labels depend only on
the common variables at the selected split, so they still
evaluate to the required label. Distinct state-variable copies
and fresh transition auxiliaries in the standard path encoding
satisfy this condition. [Shared variable theorem](ResolutionInterpolationTape.lean)

Lean builds the variable-layer tape with at most \(L(5w+7)\)
gates for axiom width \(w\), followed by a shared weight circuit.
The ordinary cut budget is
\[
8(N+1)^2+(N+1)+L(5w+7).
\]
At the gate-list level a binary weight count, binary-to-unary
decoder and suffix OR give all comparisons \(k\le j\) in
\(O(N)\) gates. For a log-bit binary counter, the prefix decoder
has \(O(N)\) nodes. The Lean bound uses the existing quadratic
weight stock. [Variable-layer tape](ParametricParityTape.lean) · [Lean cut budget](ParametricParityCut.lean)

The width-one compilation now gives samples of size
\(O(N^5+N^2g+N^2wL)\) with the same \(t\)-NOT cap, \(1/3\)
pointwise bound and exact zero. Here \(g\) is the size of the
ordinary source. The factor of \(N\) saved on the proof term
comes from one copy of the refutation graph. The layer-by-layer
compiler also works when the shared coordinates have no common
wiring of the stipulated form. [Native refutation theorem](ParametricParityResolution.lean) · [Layerwise construction](ParityPathResolution.lean)
