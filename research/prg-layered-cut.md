# Six-layer transitions with hard coherent cuts

Let \(G:\{0,1\}^n\to\{0,1\}^{m}\) be an explicit Boolean circuit, where \(n>0\) and \(m=3n\). Write \(D=G(U_n)\) and \(P=\operatorname{im}G\). For a fixed mask \(\Delta\in\{0,1\}^{m}\), put \(Q=P\oplus\Delta\) and \(D_\Delta=D\oplus\Delta\). A good mask satisfies \(P\cap Q=\varnothing\). A uniformly random mask is bad with probability at most \(|P|^2/2^m\le2^{-n}\), because every bad mask is an XOR of two points of \(P\). These are the two commitment distributions and the bad receiver masks in Naor's protocol. The circuit-size claims below assume nonuniform PRG security, so the distinguisher is allowed to hardwire the mask. HILL supplies the usual qualitative PRG assumption from appropriately secure one-way functions, with standard stretch amplification. The finite lower bound below uses the security of the stated \(G\) and makes no quantitative claim about HILL's loss. [Naor, §3](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bit.pdf#page=5) · [HILL](https://doi.org/10.1137/S0097539793244708) · [Stretch amplification, Proposition 3.6](https://www.cs.bu.edu/fac/lnd/pdf/hill.pdf#page=10)

## The graph

Use seven layers and six transitions. States in layers 1, 3 and 5 are \(n\)-bit seeds padded by zeros to width \(m\). States in layers 2 and 4 are unrestricted \(m\)-bit strings. The only start state is \(s\) at layer 0 and the only finish state is \(t\) at layer 6. Unused padded states have no incident edges. All start-to-seed and seed-to-finish edges listed below are present.

| Transition | Edge predicate |
| --- | --- |
| \(s\to u\) | Any valid seed \(u\) |
| \(u\to x\) | \(x=G(u)\) |
| \(x\to w\) | \(x=G(w)\oplus\Delta\) |
| \(w\to y\) | \(y=G(w)\) |
| \(y\to v\) | \(y=G(v)\oplus\Delta\) |
| \(v\to t\) | Any valid seed \(v\) |

Each transition is an ordinary predicate on its two named states, with \(O(m+|G|)\) gates. For a good mask the start can reach exactly the first two nontrivial layers, with all valid seeds at layer 1 and \(P\) at layer 2. The finish can be reached from \(Q\) at layer 4 and all valid seeds at layer 5. Both reachability sets are empty at layer 3. There are no other vertices in either endpoint set beyond the named start and finish themselves. Thus the two endpoint sets have a constant separator on **every** layer, independent of \(G\) and \(\Delta\). For instance, choose constant 1 on layers 0, 1 and 2 and constant 0 on layers 3 through 6. No complete path exists. Conversely, a collision \(G(u)=G(w)\oplus\Delta\) gives a complete path by taking \(v=u\). This proves the exact correspondence for the mask sampler. The finite proof also works with every start/finish word enabled and unused seed coordinates ignored. [Lean image graph](LayeredImageBridge.lean)

The fixed endpoint separator switches from 1 to 0 between layers 2 and 3. The bridge edges cross that boundary, even though none starts in the source-reachable region or ends in the finish-reachable region.

## Every coherent cut yields a one-layer distinguisher

Let \(c_i\) be the layer predicates of any coherent cut. Reachability gives \(c_2(G(u))=1\) and \(c_4(G(v)\oplus\Delta)=0\) for all seeds. The two bridge edges give

\[
c_2(G(w)\oplus\Delta)\le c_3(w)\le c_4(G(w))
\quad\text{for every seed }w.
\]

Consequently, if \(p_i=\Pr[c_i(D)=1]\) and \(q_i=\Pr[c_i(D_\Delta)=1]\), then \(p_2=1\), \(q_4=0\) and \(q_2\le p_4\). Hence

\[
(p_2-q_2)+(p_4-q_4)\ge1.
\]

One chosen component \(c_i\), \(i\in\{2,4\}\), distinguishes \(D\) from \(D_\Delta\) with advantage at least \(1/2\). For that component the two candidate tests on an input \(x\) are \(c_i(x)\) and \(c_i(x\oplus\Delta)\). Uniform measure is invariant under XOR with \(\Delta\), so one of these tests distinguishes \(D\) from \(U_m\) with advantage at least \(1/4\). Each candidate uses only one layer circuit. The mask and layer may be selected nonuniformly. There is no evaluation of \(G\) inside either distinguishing circuit. Thus there is a lower bound on coherent-cut size even when the graph is supplied with the fixed constant separators above. The earlier three-checkpoint construction also separates endpoint conditions from coherence. This example uses ordinary transitions of constant depth and gives a one-component quantitative extraction. [Earlier coherence construction](coherence-repair.md)

### Edge-distribution strengthening

Choose one of the six transitions uniformly and then sample its edge using a uniform seed. For each two-edge segment, use the same seed when coupling its two edge distributions. In particular the bridge uses \((G(w)\oplus\Delta,w)\) and \((w,G(w))\). This gives an efficiently samplable distribution supported on actual graph edges. Let \(\delta\) be the probability that arbitrary endpoint-correct layer predicates drop from 1 to 0 on a sampled edge.

If \(c_2(G(u))=0\), at least one edge of its two-step start segment drops. If \(c_4(G(v)\oplus\Delta)=1\), at least one edge of its finish segment drops. If \(c_2(G(w)\oplus\Delta)=1\) and \(c_4(G(w))=0\), at least one bridge edge drops. The sum of the three event probabilities is at most \(6\delta\). The preceding expectation inequality becomes \((p_2-q_2)+(p_4-q_4)\ge 1-6\delta\). Thus the same one-component extraction yields advantage at least \((1-6\delta)/4\) when \(\delta<1/6\). Under advantage security \(\varepsilon\), any sufficiently small candidate has \(\delta\ge(1-4\varepsilon)/6\). Constant predicates that switch at any one layer boundary attain \(\delta=1/6\).

## Transfer to calibrated triples with linear ordinary overhead

Use the rail embedding at depth 6 and state width \(m\), padding to the least arity \(N=6K-1\), \(K=2^t-1\), accommodating its raw banks. Thus \(N=O(m)=O(n)\). For a fixed layer \(i\), the embedded state \(\widehat x_i\) has one live one-hot bank, earlier banks full and later banks empty. Its weight \(w_i=(2i+1)m\) is constant on that entire state layer. The embedding gives a coherent original cut by restricting a critical cube cut to these state probes.

Take any calibrated triple for this target with \(t\) NOTs allowed per sample, and let \(S\) be the **sum** of its three gate counts. Write \(F_j\) for the sample outputs and \(R_j\) for their actual NOT-input transcript ranks. Set

\[
A=\sum_j R_j,\qquad R=\max(A-1,0),\qquad c(X)=[\,|X|+1\le 2R(X)+f(X)\,].
\]

Both \(A\) and \(A+\sum_j F_j\) are monotone. On every target drop, at least one sample sees the drop, so \(A\) increases. If the earlier sum rank is zero, monotonicity of \(A+\sum_jF_j\) from the exactly correct bottom to the false endpoint gives \(A\ge2\) there. Hence \(R\) still rises across every target drop and \(R\le3K-1\). The score \(2R+f\) is monotone and changes parity across a parity edge, so its increase is at least one there. This makes \(c\) coherent. Since \(f(0)=1\) the cut accepts zero, and its score is at most \(N\), so it rejects the top. [Calibrated cut extraction](parity-path-interpolation.md)

For either fixed layer selected by the distinguishing argument, build its restriction directly. Wire each \(x_k,\neg x_k\) once into the live bank, using \(m\) negations and shared constants. If the selected test uses \(x\oplus\Delta\), merely swap the two rails in the affected pairs. Copy each sample list once. Read its NOT-input digits as wires of that evaluation and add the three \(t\)-bit integers by two ripple adders. Compute the predecessor with saturation at zero and compare \(2R+f\) with the constant \(w_i+1\). Compute \(f\) by the majority of the three sampled outputs. This costs \(O(t)\) gates beyond the three sample lists and the live rails. Neither a copy of the ordinary target nor a Hamming counter is needed at the fixed layer. For a common fan-in-two gate-count convention the resulting distinguisher has at most

\[
S+3n+O(\log(n+2))
\]

gates. Let \(s_{1/4}(G)\) be the least Boolean gate count of a distinguisher with advantage at least \(1/4\) between \(G(U_n)\) and \(U_m\). Every calibrated triple for every good mask satisfies \(S\ge s_{1/4}(G)-3n-O(\log(n+2))\). In a different fixed finite gate basis the conversion changes the constant factor. At least one sample has a third of the resulting sum lower bound.

For a uniform PRG evaluator, a randomized polynomial-time sampler writes the explicit target gate list after taking a uniform \(\Delta\). It outputs an admissible and hard target with probability at least \(1-2^{-n}\), with hardness measured by \(s_{1/4}(G)\). Fixing one good mask at each length gives a nonuniform family of admissible targets. The argument does not test the mask and needs no efficient deterministic method of finding one. Standard nonuniform pseudorandomness makes the lower bound superpolynomial. Exponential quantitative conclusions require an explicit corresponding security bound on \(G\).

A fixed uniformly computable polynomial list of masks, chosen independently of the generator, cannot guarantee a good one across all secure generators. Modify a secure generator at one seed to output zero and at one additional seed for each listed mask to output that mask. The modified generator is still uniform and its output law changes in total variation by only \(\operatorname{poly}(n)2^{-n}\). Every listed mask is now an XOR of two outputs. This leaves open a deterministic construction of a good mask from the generator description itself.
