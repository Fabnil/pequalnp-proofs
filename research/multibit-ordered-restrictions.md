# Ordered programs with bounded adaptive probes per transition

An ordered program has a fixed schedule of layers on a chain of width \(w\), a fixed start, and a fixed terminal acceptance set. At each layer a deterministic decision tree of depth at most \(k\) probes raw input bits and outputs the **whole nondecreasing transition map**. A tree may have a large union of variable labels. For a full input \(x\), let \(r_i(x)\) count the trees whose executed path reads bit \(i\), and let \(Q\) be an upper bound on \(\sum_i r_i(x)\) for every input. Delete repeated probes of a bit within a tree, so this sum counts actual probes of the map evaluator along its paths. The raw input bits are mutually independent in the uniform distribution.

Set
\[
L_R(m)=\frac{(2m)^{1/2^{R-1}}}{2},\qquad B_R(w)=(w-1)(1+(R-1)w).
\]
The [unary ordered-program theorem](ordered-mod-bounded-occurrence.md) bounds absolute uniform parity correlation by \(B_R(w)/\sqrt{L_R(m)}\) when at most \(R\) instructions use each of \(m\) variables. It gives \(B_R(w)\ge 2^{-(p-1)}\sqrt{L_R(m)}\) for an exact nonconstant predicate of weight modulo \(p\), provided \(L_R(m)\ge p\). The restrictions below transfer both conclusions without replacing adaptive depth by the union size of the decision trees.

## A baseline conflict bound

Fix any full assignment \(x\). For each map tree let \(P\) be its execution path at \(x\), of length \(\ell\le k\), and let \(P_i\) be its path at \(x^{\oplus i}\) for each \(i\) read on \(P\). Put an edge between two coordinates if both occur on \(P\), or if one occurs on \(P\) and the other's label occurs on the first coordinate's alternative path. Ignore self-loops and multiplicities. Use the union of these graphs over layers.

If \(I\) is independent, fix every bit outside \(I\) to its value at \(x\). Each tree reads at most one variable from \(I\). In a given tree the path \(P\) contains at most one such variable, say \(i\). If it contains none, or if that bit keeps its value, the path does not change. If it flips, the path is \(P_i\), since by independence none of its other tested bits lies in \(I\). The restricted map is unary or constant, and its only possible variable is a baseline-path variable. This implication and the corresponding query-path identities are checked in [Lean](BaselineProbeRestriction.lean) · [Axiom audit](baseline-probe-restriction-audit.log).

There is a small graph bound even for large union scopes. For a variable at depth \(d\) on a baseline path, the alternative path shares the first \(d\) queries and the query to that variable. It has at most \(k-d-1\) probes afterward. Thus the total number of baseline and alternative edges per tree is at most
\[
\binom\ell2+\sum_{d=0}^{\ell-1}(k-d-1)=\ell(k-1).
\]
Summing over the trees gives at most \(Q(k-1)\) edges for each fixed \(x\).

If the whole evaluator has \(r_i(x)\le R\) for every \(i,x\), use all coordinates, giving at most \(RN(k-1)\) edges. A graph with \(N\) vertices and \(E\) edges has an independent set of size at least \(N^2/(N+2E)\). Select vertices preceding all their neighbors in a random order and apply Cauchy–Schwarz to their inclusion probabilities \(1/(\deg(i)+1)\). Thus a baseline restriction leaves
\[
m\ge \frac{N}{1+2R(k-1)}
\]
independent bits, each now appearing in at most \(R\) unary instructions. For exact nonconstant weight modulo \(p\), fixing outside bits translates the modular predicate by a constant and the unary lower bound applies. For fixed \(p,k,R\), the width is \(\Omega(N^{1/(4\cdot 2^{R-1})})\).

For the special case of fixed scopes \(S_t\) with \(|S_t|\le k\), and each variable belonging to at most \(R\) scopes, use the static graph of scopes instead. Its maximum degree is at most \(R(k-1)\). An independent set of size at least \(N/(1+R(k-1))\) works for **all** outside assignments, so the unary correlation result also averages directly in that case.

For \(R=1\) and \(m\ge p-1\), exact modular weight has the stronger linear-width consequence \(w\ge m-p+2\) on the unary restriction. Let \(d>1\) be the least period of the Boolean predicate of residues modulo \(p\). As long as at least \(p-1\) bits remain, each reached state determines the prefix residue modulo \(d\). If two distinct residues could reach the same state, the same suffix assignments would give the two translated predicates equal values at every shift \(0,\ldots,p-1\), contradicting least period. Write down the residue labels of the reachable states in chain order, omitting successive copies of a label. The branches zero and one embed this word and its residue shift by one, respectively, as subsequences in the next compressed label word. Nondecreasingness and the distinct successive labels in either image ensure that they use different successive runs. If the run count did not increase, both embeddings would have to use every run, which is impossible as \(d>1\). After \(m-p+1\) steps the chain has at least \(m-p+2\) states. Thus an exact forced modular probe with \(R=1\) has \(h=\Omega_p(N/k)\) when \(N/k\) grows without bound.

## Unbiased adaptive exposure for parity correlation

The baseline-independent set depends on a full assignment, which need not give an unbiased random subcube. To retain uniformity expose bits by the following protocol. Choose a tentative live set \(W\) by retaining each bit independently with probability \(\delta\). Expose the bits outside \(W\). Then process the map trees one at a time. Walk the current tree using exposed values until reaching its first live variable \(i\), if any. Keep \(i\) live during this tree and explore both branches with the corresponding value of \(i\). Whenever either continuation queries another live bit \(j\), expose its actual value and continue. Previously exposed values can be used in either branch. At the end of the tree, its map depends on at most \(i\). Later exposures preserve that property. If no live variable is queried, the map is fixed.

The schedule of each reveal uses only \(W\) and previously exposed answers. Hence, conditional on a completed transcript, all remaining bits are uniform and independent, and the program on that subcube consists of fixed maps and unary instructions. Each essential unary variable at a tree belongs to its executed path for **every** input compatible with that transcript, because all queries before the designated variable follow fixed exposed answers. Its unary instruction count is therefore at most its actual probe count on each compatible full input.

Fix \(x\) for the cost analysis. At the moment of processing a tree, its starting designated variable \(i\) was on \(P\), and any additional exposed bit \(j\) lies on \(P\) or \(P_i\). Each explored branch uses the actual values of all variables apart from its test value of \(i\). Thus every additional reveal charges an edge of the baseline conflict graph at \(x\) with both endpoints in \(W\), regardless of which reveals occurred in previous trees. Once the edge is charged, one of its endpoints ceases to be live, so no edge is charged twice. The expected number of additional exposures over \(W\) is at most \(\delta^2 Q(k-1)\).

Suppose first that \(r_i(x)\le R\) for all \(i,x\), so \(Q\le RN\). For \(0<\epsilon<1\), take
\[
\delta=\frac{\epsilon}{8(1+R(k-1))},
\qquad m_0=\big\lfloor\delta N/4\big\rfloor .
\]
If \(\delta N\ge8\ln(2/\epsilon)\) and \(m_0\ge1\), the chance of fewer than \(m_0\) survivors is at most \(\epsilon\). Indeed \(|W|\ge\delta N/2\) except with probability at most \(e^{-\delta N/8}\), and the number of exposures exceeds \(\delta N/4\) with probability at most \(4\delta R(k-1)\) by Markov. These bounds hold pointwise in the background input \(x\). On every successful transcript, use the unary theorem and average over the revealed answers. The fixed parity contribution of the exposed bits is merely a sign. Thus the original absolute uniform parity correlation is at most
\[
\epsilon+ \frac{B_R(w)}{\sqrt{L_R(m_0)}}.
\]
The forced-cut application therefore preserves the polynomial exponent at fixed \(R,k\) and fixed positive prediction advantage as well.

## Total probe budget with no uniform occurrence cap

Write \(\lambda=Q/N\). Fix \(0<\kappa\le1\), set \(\gamma=\kappa/(1+\kappa)\) and \(R=\max(1,\lceil(1+\kappa)\lambda\rceil)\). On every input, at least \(\gamma N\) bits have actual probe count at most \(R\). Use the same exposure protocol with
\[
\delta=\frac{\epsilon\gamma}{8(1+\lambda(k-1))},
\qquad m_0=\big\lfloor\delta\gamma N/4\big\rfloor .
\]
On any fixed input, \(W\) contains at least \(\delta\gamma N/2\) of the low-count bits except with probability \(e^{-\delta\gamma N/8}\). Additional exposures remove fewer than \(\delta\gamma N/4\) bits except with probability \(4\delta\lambda(k-1)/\gamma\). The unary program's essential occurrence counts are determined by the transcript and are at most the original actual counts on that input. Consequently one can expose all remaining variables with unary count above \(R\), keeping an unbiased subcube with at least \(m_0\) live variables except with probability at most \(\epsilon\), when \(\delta\gamma N\ge8\ln(2/\epsilon)\) and \(m_0\ge1\). The same displayed correlation bound follows. If the program computes nonconstant weight modulo \(p\) exactly, take any successful subcube and apply the exact unary theorem when \(L_R(m_0)\ge p\).

In particular, if \(w,k\le(\ln N)^C\) for fixed \(C\), then exact nonconstant weight modulo fixed \(p\), and fixed positive uniform parity advantage, both require
\[
Q\ge N\big(\log_2\ln N-\log_2\ln\ln N-O(1)\big).
\]
Assume \(\lambda\le2\log_2\ln N\), since greater values already imply the conclusion. Take \(\kappa=1/\ln\ln N\) and fix \(\epsilon>0\) smaller than the guaranteed parity correlation, or any fixed \(\epsilon<1\) for the exact case. Then \(R=\lambda+O(1)\), \(m_0\ge N/(\ln N)^{O(C+1)}\), and \(\ln B_R(w)=O_C(\ln\ln N)\) when the bound can be nonzero. Taking logarithms of the exact or correlation inequality forces \(2^R=\Omega(\ln N/\ln\ln N)\). If \(L_R(m_0)<p\), the desired inequality for \(R\) already follows from this alternative.

## Transfer to a fixed coherent-cut probe

Assume every full product on an \(M\)-state chain has rank at least \(M-h\), the graph is safe on every input, and the fixed probe's label is forced to equal the target. Every contiguous subproduct has rank at least \(M-h\), so all suffix trajectories from the given state stay within \(h\) states on either side of it by the displacement bound. Clamp every letter to that band, preserving each trajectory and monotonicity. The clamped whole-map evaluator uses the same decision tree since each leaf map can be clamped without probes. The suffix output is the test of the fixed forbidden set because its complement is a coherent cut. Apply the bounds with \(w\le2h+1\) to that suffix.

There is a related state-specific model. If evaluating \(f_t(s)\) costs at most \(k\) probes, evaluate all states of the band and cache a bit's first answer within the layer. This gives a whole-map tree of depth at most \(kw\). If for every \(x\) each bit is queried in at most \(R\) layers in the union of these executed evaluations over all band states, the preceding bounded-occurrence result gives \(w=\Omega((N/k)^{a/(1+a)})\) for fixed \(R,p\), where \(a=1/(4\cdot2^{R-1})\). A bound on the one reached state's probes does not give that union-layer bound. In particular the maps \(f_x(s)=s+x_s\) for \(s<w-1\), with \(f_x(w-1)=w-1\), are nondecreasing for every \(x\), have scalar depth one, and require \(w-1\) probes to output the whole map. This distinction is why all adaptive-depth theorems above explicitly count access to the whole map or impose the union-layer condition for state evaluations.
