# Static quadratic ordered cuts with a fixed low start

For any fan-in-two Boolean circuit \(G\) of size \(m\) and depth \(D\) on \(n\) inputs, there is a safe ordered deterministic graph with a single time-independent transition on a full binary numerical chain. The transition has joint degree at most two over every field. The graph has \(O((n+m+1)(D+1))\) state bits and \(O(D+1)\) layers. The start set is all high fields \(x\) with the same fixed low field, and the forbidden terminal condition is one bit. At a fixed layer, with a fixed low field, every coherent cut equals \(G(x)\) on the raw high field. This construction uses neither an accepting-trace predicate nor a trace in the probe.

The main additional operation is a constant-size, injective, zero-preserving cleanup of a gate bit. It replaces the gate bit by a short fixed scratch word on correctly computed packets while retaining an arbitrary payload below it. Injectivity on raw packets is essential. A noninjective higher packet update could expose a reversed comparison in lower packet updates.

## A gate bit becomes fixed scratch

In a packet, let a higher prefix contain an enable \(e\) and two input bits \(u,v\). One or both input bits can be fixed constants or come from the separately preserved high field. The next bit \(a\) is to be cleaned. Let \(H:\{0,1\}^2\to\{0,1\}\) be its expected gate function, and let \(z\) be any payload word below \(a\). Every phase below copies the prefix and the payload unchanged.

First replace \(a\) by the two-bit word \((a,e(1-a))\), most significant bit first. For fixed \(e\) this is an injective increasing map on the raw bit \(a\). In an enabled packet it is one-hot at coordinate \(a\), with coordinates increasing from least to most significant. In a wholly zero packet it is zero.

Consider the following six strictly increasing maps of an integer cursor coordinate \(w\):

1. Add \(3u\).
2. Add \(6v\).
3. For \(0\le w<12\) write \(w=3r+t\), with \(0\le t<3\), and mark it as
   \[
   5r+t+1-H(r\bmod 2,\lfloor r/2\rfloor).
   \]
   For \(w<0\) leave it unchanged, and for \(w\ge12\) send it to \(w+8\).
4. Subtract \(10v\).
5. Subtract \(5u\).
6. Subtract 1.

The mark is increasing within each three-position group. Between groups its first value exceeds the previous last value, since the increase in base is five, the span is two, and the Boolean offset can drop by at most one. Its displacement is between zero and eight everywhere, including the two extensions. All other phases are signed translations of magnitude at most ten.

To implement each phase on the *entire raw word*, assign physical position \(i\) the integer coordinate \(i-B\), initially \(B=0\). If the current phase is \(f\), copy every raw bit at position \(i\) to position
\[
f(i-B)+B+10
\]
in the next word. Increase the offset by ten and the word length by twenty. All destinations lie between \(i\) and \(i+20\). The position map is strictly increasing and has no omitted source. The resulting word map is injective and strictly increasing in numerical order, not just on one-hot words. A fixed phase uses only copies and zeros. A phase controlled by one of \(u,v\) selects one of two source bits for each output position, with an absent source represented by zero. This selection is quadratic. Thus every word phase is ordered, injective, degree at most two and zero-preserving on an all-zero source word.

On an enabled packet with \(a=H(u,v)\), after phases 1 and 2 the integer coordinate is \(3r+a\), with \(r=u+2v\). Marking gives \(5r+a+1-H(u,v)\). The three subtractions leave \(a-H(u,v)=0\). Thus the final scratch word, of length \(2+6\cdot20=122\), is one-hot at physical coordinate 60 independently of \(u,v,a\). The arbitrary payload \(z\) has been retained exactly. No conversion to a shorter word or noninjective projection is used.

For a layer of circuit gates, perform these seven phases on all the bits of that layer in parallel. Their operands are in the retained earlier layers and are therefore above all the words being transformed. For fixed values of the retained prefix, each local word map is injective and increasing. Their product in the original field order is injective and increasing in lexicographic order. If two packets differ in the retained prefix, that unchanged prefix decides the ordering. The same parallel operation cleans an entire layer of input snapshots, with their expected values \(e x_i\) formed from the flag and the externally preserved high bits.

## Pipeline order and the single pulse

Use the [packet pipeline](static-quadratic-circuit-pipeline.md), with a low block for every phase boundary, from most significant to least significant. The high \(x\) field is retained. The static transition \(F\) sends each source packet to its successor block by its designated phase map. The first block is set to zero, and the final source block is discarded. For fixed high \(x\), if two raw states first differ in a transported source block, all earlier output blocks agree and the first differing source block is mapped injectively and in order. If they differ only in the discarded final block, their images agree. This proves numeric monotonicity on the entire chain.

At layer zero use only the first packet block, containing the flag \(e=1\), with all other low positions zero. All phases preserve a wholly zero packet. There is therefore exactly one enabled packet, in the block for the current layer. At every other block the low word remains zero.

All circuit layers are evaluated as before. The input snapshot appends \(e x_i\) below a copy of \(e\). Each circuit layer copies the whole old packet and appends its new gates, using AND \(uv\), OR \(u+v-uv\), gated NOT \(e(1-u)\), and zero or \(e\) for constants. Include a copy of the circuit output \(b=G(x)\) at the lowest position of the packet.

Then, in reverse depth order, clean all gate layers and finally the input snapshot layer by the seven-phase operation. The flag is retained throughout, and the payload \(b\) and any already normalized scratch below the current layer are copied. Each gate layer is cleaned while its operands still exist. At the middle layer the live packet contains only the flag, fixed scratch words in fixed positions, and \(b\). All other blocks are zero. The probe is this low field with \(b=1\), with the original high \(x\) bits left free.

The suffix takes a second snapshot of \(x\), appends the values of a fresh evaluation \(c=G(x)\), and appends a terminal flag \(b(1-c)\). These phases retain the old packet as a high prefix and hence are also ordered injections. The only taboo is that the terminal flag is one. The actual start uses \(b=c\) and is safe. If \(G(x)=1\) it reaches the probe. If \(G(x)=0\) the probe reaches taboo. Forward closure and the endpoint conditions force the claimed label in both cases.

Snapshotting, prefix computation and payload copy use \(D+2\) phases. Cleaning uses \(7(D+1)\). The suffix uses \(D+2\), giving \(9D+11\) phases in this layout. Every packet has \(O(n+m+1)\) bits, since each erased bit is replaced by a fixed constant number of scratch bits. All output row descriptions, including these indices, have polynomial length and can be computed from the circuit.

## Consequences

This gives every \(\mathsf{P/poly}\) function as a forced label with a literal projection and the same unconditional low-field start for every parameter \(x\). The earlier static upper bound by orbit stabilization and direct suffix evaluation still applies. For uniform \(\mathsf P\)-hardness one can serialize a topologically listed Circuit Value instance and hardwire its assigned inputs. There is then just one start state. At the full horizon only the initial one-bit packet can still influence the output, and its two values remain distinct by injectivity. The full rank is exactly two and this promised forced-label problem is \(\mathsf P\)-complete under logspace reductions. [Ladner's Circuit Value theorem](https://cir.nii.ac.jp/crid/1360292620927015040)

The parameter-monotone lower bound also survives the unconditional starts. For a monotone \(G\), close reachability under within-layer increases of the high field \(x\) while leaving all low bits alone. The oldest packet's two snapshots satisfy \(x_{\rm prefix}\le x_{\rm suffix}\). The cleanup copies the payload bit even if a change in \(x\) makes some input-snapshot scratch fail to normalize. The suffix reads only the flag, the payload, and its own newly computed values. Its terminal flag is therefore \(G(x_{\rm prefix})(1-G(x_{\rm suffix}))=0\). This enlarged reachability set is a genuine coherent cut monotone in \(x\). A syntactically positive circuit for any coherent cut restricts to a monotone circuit for \(G\). The [3Xor-Sat monotone lower bound](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ITCS.2019.38) thus gives \(2^{N^{\Omega(1)}}\) cut size with a polylogarithmic horizon and unconditional starts, where \(N\) is the number of parameter bits.

The general raw-packet order lemma is in [QuadraticPacketOrder](QuadraticPacketOrder.lean). New Lean checks the fixed integer mark, its displacement and monotonicity, the in-bounds copy offsets, and the exact eraser readout. The complete compiler and complexity consequences are written proofs. The finite replay checks all 16 local gate tables and all four operand pairs. [Lean](SimpleStartEraser.lean) · [Axiom audit](simple-start-eraser-audit.log) · [Replay](check-simple-start-eraser.py) · [Output](simple-start-eraser-replay.log)

The compute-copy-clean sequence preserves the output while clearing working storage. Here the cleanup uses increasing embeddings of cursor words to satisfy raw numerical order and degree two. [Bennett, Logical Reversibility of Computation](https://www.cs.princeton.edu/courses/archive/fall06/cos576/papers/bennett73.html)
