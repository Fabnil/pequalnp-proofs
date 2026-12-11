# Coherent cuts for monotone interpolation on a common four-state graph

Let \(U,V\subseteq\{0,1\}^n\) have polynomial-time certificate predicates \(R_+(x,u)\) and \(R_-(x,v)\), for certificate lengths \(a,b\). Suppose no \(x\in U\) is coordinatewise at most a \(y\in V\). Equivalently, the upward closure of \(U\) and the downward closure of \(V\) are disjoint. An interpolant is a monotone Boolean function \(f\) that is one on \(U\) and zero on \(V\).

**Theorem.** There is one uniform safe ordered graph for this pair of predicates, with four states, horizon \(8\cdot 2^{n+a+b+2}\), and a transition decoder using one copy of each predicate and a constant number of further gates. It has an explicit ordinary coherent cut of size at most \(v_++16\), where \(v_+\) is the gate count of \(R_+\). A coherent cut monotone in the full data field yields an interpolant by fixing the other input ports and using at most two constant gates. Conversely, a circuit for any interpolant yields such a cut with at most 14 additional gates. A fixed recoding of the phase and state fields gives a strictly positive construction in all ports with at most five additional gates. All cut and interpolant size comparisons use bounded-fan-in AND and OR, unary NOT where permitted, and shared constants and free wires.

Here the data field consists of all \(N=n+a+b+2\) bits \(z=(x,u,v,e_+,e_-)\). Data monotonicity compares \(z\le z'\) at the same within-block phase and the same state. An ordinary circuit may compute a semantically data-monotone function. The data-positive basis restricts gates using data to AND and OR and allows arbitrary computations on the separate phase and state ports. The two size comparisons apply both in the unrestricted basis subject to semantic data monotonicity and in the data-positive basis.

## Certificates bracket a neutral probe

Use the verified predicates
\[
A(z)=\neg e_+\land R_+(x,u),\qquad B(z)=e_-\land R_-(x,v).
\]
The accepts at the two witness positions are \(\neg A(z)\) and \(\neg B(z)\), respectively. Both cannot be zero, since \(U\cap V=\varnothing\). Thus there is always a witness. If \(A(z)=1\), the unique witness is 1. If \(B(z)=1\), the unique witness is 0. Otherwise either witness works.

For the probe of \(x\), use the neutral block
\[
\pi(x) = (x, 1^a, 0^b, 1, 0).
\]
Here both predicates always vanish, so every neutral block has precisely the same eight transitions. If \(x\in U\), a certificate gives a block \((x,u,0^b,0,0)\le\pi(x)\). If \(x\in V\), a certificate gives a block \((x,1^a,v,1,1)\ge\pi(x)\). Neither certificate is used as input to the probe, and neither is built or supplied to the transition circuit at that probe.

## The aligned clock and both directions

Use the six four-state maps of OrderedWitnessCut, denoted by \(J,T,K,U_0,Z,I\) for entry, set, expose, clear, exit and identity. The eight edges in block \(z\) apply \(J\), then two guarded \(T\) updates, then \(K\), then the two guarded \(U_0\) updates in the same order, then \(Z,I\). A guard that is false selects \(I\). All updates are nondecreasing on the represented chain \(0<1<2<3\). The endpoint predicates admit exactly the low states at the start and forbid exactly the high states at the finish. Every block fixes states 0 and 2 from entrance to exit, and sends all inputs to the corresponding high-bit class. In particular the graph is safe.

The cut probe is state 1 at phase 5, between the two clear updates. In a block with \(A=1\), the actual trajectory from the start reaches this probe, because only witness 1 is enabled and the first clear update is therefore the identity. In a block with \(B=1\), the second clear update is the identity and the suffix from the probe goes through \(Z\) to state 2, which subsequent blocks preserve. Every coherent cut accepts the first kind of probe and rejects the second. This forward and backward forcing holds in the single whole graph. At the neutral block neither condition applies. Indeed the ordinary cut below rejects the phase-5 probe for every neutral block, including the positive inputs. It is the required data monotonicity that propagates the two certified labels to \(\pi(x)\).

The clock has \(N+4\) layer bits including the layer \(8\cdot2^N\), and two state bits. Probe wiring in ordinary binary time is \(0\Vert \pi(x)\Vert 101\) and the fixed state code for 1. No additions or arithmetic on exposed bits are needed. Fixing all constant fields of a data-monotone cut yields an interpolant. If the cut is data-positive, the same restriction and constant propagation yield an AND/OR interpolant. The number of raw data ports \(N\) includes both certificate lengths and flags, even though only \(n\) ports are live in the projection.

For the reverse direction, select witness \(s(z)=f(x)\). This is valid because \(A\) implies \(x\in U\), and \(B\) implies \(x\in V\). At every phase accept state 0. Accept state 1 everywhere except at phase 6, and at phase 5 accept it exactly when \(s(z)=1\). Reject both high states. If \(s(z)=0\), the phase-4 update clears state 1. If \(s(z)=1\), the phase-5 update clears it. The exit therefore acts on state 0 only, and all block boundaries use the same low label. This proves edge coherence and monotonicity in the data. For the ordinary upper bound choose \(s=A\) instead. It is a valid selector regardless of how the prefix flags and certificate bits vary with \(x\). No interpolant is needed for this ordinary cut.

For phase bits \(t\) and state high and low bits \(h,l\), the full label circuit is
\[
\neg h\land\bigl(\neg l\lor(\neg[t=6]\land(\neg[t=5]\lor s))\bigr).
\]
Two 3-bit equality tests and the remaining logic cost at most 14 gates. The last layer has phase bits zero, so the same circuit gives the correct terminal label. Computing \(A\) adds at most two gates to the one verifier copy. The decoder can use one copy of each verifier, decode one of a constant number of phase cases, and verify the applicable update on two state bits with constant overhead. Its bit length including wire indices is \(O((N+v_++v_-+1)\log(N+v_++v_-+2))\). If a format explicitly checks that two supplied layer addresses are successive, the increment check adds \(O(N)\) gates. The underlying layered graph here already enforces adjacent-layer edges.

### Monotonicity in all address bits

Ordinary binary phase bits cannot all be required positive. At fixed data and state 1, phase 4 is forced to one since every block has a witness. Phase 6 is forced to zero because the exit sends state 1 to state 2. The raw phase codes satisfy \(100\le110\). This is a semantic impossibility, independent of circuit size.

Instead encode phase 6 by \(000\), phase 5 by \(001\), and the other six phases by any fixed bijection to \(010,\ldots,111\). This is a fixed change of the address code, with a constant-size inverse on the phase field. Encode the state by the two bits \(h,l\) of \(3-q\). Then the full label is
\[
h\land\bigl(l\lor k_2\lor k_1\lor(k_0\land s)\bigr)
\]
where \(k_2k_1k_0\) is the coded phase. It is positive in all inputs if \(s\) is positive in the data. The terminal code uses the fixed code of phase 0, which still gives the low label. The probe keeps the same literal data projection. This version counts five gates above the selector and does not use the leading layer bit in the cut. The graph decoder may use negations when reading its coded phase and state ports.

## An independently checkable upper criterion

Suppose the two certificate predicates are presented as CNFs, or use auxiliary local gate variables to express them as CNFs. Use independent shadow inputs \(x_+,x_-\) and new shared bits \(y\). Form the two CNFs
\[
(R_+(x_+,u)\land x_+\le y)\qquad\text{and}\qquad(R_-(x_-,v)\land y\le x_-).
\]
The shared variables \(y\) occur positively only in the first CNF and negatively only in the second. A supplied resolution refutation of their conjunction can be checked line by line, without knowing the selector or testing all inputs. It gives a monotone interpolant with at most two gates per resolution inference and two shared constants. To see the gate count, split each proof clause into its left and right literals, putting positive shared literals on the left and negative shared literals on the right. The label \(F_C(y)\) of clause \(C\) satisfies that the left CNF implies \(C_{\rm left}\lor F_C\) and the right CNF implies \(C_{\rm right}\lor\neg F_C\). Give a left axiom label zero and a right axiom label one. Use OR for a left private pivot and AND for a right private pivot. For shared pivot \(y_i\), use \(F_+\lor(y_i\land F_-)\), where the subscripts indicate the pivot's sign in the two premises. These assignments preserve the two implications. The empty clause gives the interpolant. Adding the cut's five or fourteen gates provides a small cut from a checkable proof certificate. The proof construction is standard monotone feasible interpolation. The ordered clock supplies the converse circuit projection and the ordinary-cut comparison. [Pudlák, *The Lengths of Proofs*, feasible interpolation](https://users.math.cas.cz/~pudlak/length.pdf)

## A uniform separation for bipartite perfect matching

Use adjacency matrices of bipartite graphs with \(r\) vertices on each side. Set \(U\) to the graphs with a perfect matching and \(V\) to the graphs without one. These are upward and downward closed, respectively. A positive certificate lists a permutation supported by the adjacency matrix. A negative certificate lists sets \(S\) on the left and \(T\) on the right such that all edges from \(S\) end in \(T\), together with an injection from \(T\) into \(S\) and a missed member of \(S\). This certifies \(|N(S)|\le|T|<|S|\), and Hall's theorem supplies such a certificate whenever there is no perfect matching. Both certificates have \(O(r\log(r+1))\) bits, and testing each takes \(O(r^2\log(r+1))\) bounded-fan-in gates. The tests use address equality, membership and pairwise distinctness. Thus \(N=r^2+O(r\log(r+1))\), with an explicit uniform polynomial-size ordinary cut. The certificate checks also have polynomial-size constant-depth circuits with unbounded fan-in: test equality and membership in parallel, then conjoin the permutation or Hall-certificate conditions. The ordinary cut inherits this depth bound. [Hall's theorem and the augmenting-path proof](https://www.cs.unibo.it/babaoglu/courses/cas00-01/tutorials/GraphTheory.pdf#page=40)

Every data-positive cut gives a monotone matching circuit at the neutral probes. Rao's bipartite perfect matching lower bound therefore forces cut size \(\exp(\Omega(\sqrt r))=\exp(\Omega(N^{1/4}))\) on this same graph family. The recoded version gives the same bound for fully AND/OR indexed cuts and has a fully monotone cut of finite size. An ordinary circuit for matching also yields a semantically data-monotone cut of polynomial size. This locates the lower bound in the gate basis, with no claimed size separation against semantically monotone circuits that allow unrestricted gates. [Rao, *Monotone circuit lower bounds from spread matchings*, revision 5](https://eccc.weizmann.ac.il/report/2026/129/revision/5/download/)

The existing unique-witness construction already gives a monotone circuit lower bound by encoding a polynomial computation in a witness transcript. Here the block reads only one-bit witnesses, all designated local block words are identical, and the ordinary upper bound uses a certificate checker even for a pair without an efficient ordinary interpolant. The difference is the transfer of information between comparable data blocks, which is required only of the data-monotone cut. [Previous construction in the fork](https://github.com/Fabnil/pequalnp-proofs/blob/7d67f3820ef2ae752710e1da7fef310e5893fcb4/research/unique-witness-cut-search.md)

## Every disjoint NP pair via two rails

For any disjoint pair \(U,V\), replace \(x\) by \(\rho(x)=(x,\neg x)\) and require the certificate predicates to validate the paired rails. The set of valid rail words is an antichain: \(\rho(x)\le\rho(y)\) implies both \(x\le y\) and \(y\le x\). The lifted pair thus has disjoint upward and downward closures. The graph has \(N'=2n+a+b+2\) data bits and still has an ordinary cut using just a copy of the positive certificate predicate, \(O(n)\) rail checks, and constant overhead.

Any ordinary separator circuit for \(U,V\) can be compiled to a positive separator on the lifted input. Propagate both rails of each gate, using De Morgan's laws to compute the complement rails and swapping rails at NOT gates. This uses at most two gates per binary gate and requires correctness only on valid rails. Conversely a positive cut yields a separator on the original input by reading its neutral probe and supplying one NOT per original bit to form \(\rho(x)\), plus at most two shared constants. Thus polynomial-size positive cuts throughout this lifted family are equivalent to polynomial-size ordinary separators for every disjoint NP pair. This statement also applies to the recoded fully positive cuts. A superpolynomial positive cut lower bound after the two-rail lift would imply \(\mathrm{NP}\not\subseteq\mathrm{P/poly}\), since a polynomial-size decision circuit for \(U\) would be a separator. A total monotone function in \(\mathrm{NP}\cap\mathrm{coNP}\) is one special case. Existing monotone matching bounds do not imply the lifted lower bound, because the lifted matching predicate admits a small positive circuit by the dual-rail construction.

## Verification scope

[OrderedCutMonotoneInterpolation.lean](OrderedCutMonotoneInterpolation.lean) checks the exact padded graph, the readout in both forced cases, existence of the ordinary cut, and `clock_iff_projected_separator` for arbitrary finite comparison relations and projected certificate positions. [OrderedMonotoneSelection.lean](OrderedMonotoneSelection.lean) checks the general equivalence between data-monotone clear-scan labels and isotone witness ranks. The Boolean field layout, gate arithmetic, proof-to-interpolant calculation and literature lower bound are given above in text.

The [two-state interpolation clock](binary-monotone-clock.md) realizes the same transfer with one reset per block and a top-address comparison. Its ordinary cuts also admit a one-NOT bound.

For ordinary circuits, a [three-state separator clock](three-state-separator-clock.md) forces a separator at the probes of every coherent cut. It scans both certificates directly and uses the separator alone to compile a cut.
