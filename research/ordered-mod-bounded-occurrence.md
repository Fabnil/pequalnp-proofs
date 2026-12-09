# Bounded-read ordered programs for modular weight

Consider a fixed, input-oblivious list of instructions on a chain of width \(w\). Each instruction either applies a fixed nondecreasing self-map or names one input bit and uses one of two nondecreasing self-maps according to that bit. The start state and final acceptance mask are fixed. The instruction schedule may revisit bits in any order.

**Theorem.** Suppose each of the \(N\) bits occurs at most \(R\ge 1\) times. Set \(L=(2N)^{1/2^{R-1}}/2\). For parity, the absolute correlation of the output with parity under uniform inputs is at most
\[
\min\!\left(1,\frac{(w-1)(1+(R-1)w)}{\sqrt L}\right).
\]
For \(L\ge p\), if the program computes a fixed nonconstant Boolean predicate of weight modulo \(p\ge 2\) exactly, then
\[
(w-1)(1+(R-1)w)\ \ge\ 2^{-(p-1)}\sqrt L.
\]
For fixed \(R,p\), the necessary width is \(\Omega_{R,p}(N^{1/(4\cdot 2^{R-1})})\). The same width lower bound holds for parity prediction with any fixed positive advantage over \(1/2\).

## Influence of an ordered read-once scan

For any finite-valued function \(F\) write \(\operatorname{Inf}_i(F)=\mathbb P[F(X)\ne F(X^{\oplus i})]\) under uniform \(X\), and sum over \(i\) for total influence. Consider a read-once scan of \(m\) bits with fixed start state. Relabel in scan order, and let \(f\) be the indicator that the final state is at least a specified chain point. Fix the suffix \(x_{>i}\). For \(b=0,1\) the composed suffix after branch \(b\) of instruction \(i\) is nondecreasing. The two pullbacks of the terminal threshold to the states just before instruction \(i\) are therefore nested upper intervals. Thus \(f(x_{<i},0,x_{>i})-f(x_{<i},1,x_{>i})\) has the same weak sign at every prefix. Write \(\sigma_i(x_{>i})\in\{-1,1\}\) for that sign, choosing either when both pullbacks coincide.

Set \(Z_i=\sigma_i(X_{>i})(-1)^{X_i}\). These variables have mean zero and are pairwise orthogonal, since for \(i<j\), \(Z_j\) is determined by \(X_{>i}\) while \(\mathbb E[Z_i\mid X_{>i}]=0\). Averaging over \(X_i\) gives \(\operatorname{Inf}_i(f)=2\mathbb E[f(X)Z_i]\). With \(Z=\sum_i Z_i\), Cauchy–Schwarz and \(\operatorname{Var}(f)\le 1/4\) give
\[
\operatorname{Inf}(f)=2\mathbb E[(f-\mathbb E[f])Z]\le 2\sqrt{\operatorname{Var}(f)m}\le\sqrt m.
\]
In fact \((Z_i)_i\) is a uniform Rademacher vector by triangular inversion from the last bit to the first, so \(2\mathbb E[fZ]\le\mathbb E|Z|\) gives the usual sharper constant. The \(\sqrt m\) estimate suffices here.

For a scan starting from a specified state, a change in the ending state changes at least one of the \(w-1\) nontrivial terminal thresholds. By a union bound its total influence as a state-valued function is at most \((w-1)\sqrt m\). For the entire transition map of a scan, union bound over its \(w\) starting states to obtain \(w(w-1)\sqrt m\). An arbitrary fixed postprocessing of a state or transform has no larger influence.

## Extracting scans from an arbitrary schedule

Pad with dummy reads so each variable occurs exactly \(R\) times. A dummy read uses the identity on either branch. We construct a set \(I\) of at least \(L\) live variables so that their schedule can be viewed as at most \(R\) serial scans after fusing consecutive occurrences of the same live variable. The index order may differ between scans.

After retaining the first \(r\) slots of each of the current \(m\) live variables, maintain a decomposition into at most \(r\) scans. Every scan consists of disjoint blocks, one per current variable, in some order. For \(r=1\), the first occurrence of each variable makes one scan. To add the next slot, let \(B_i\) be the last scan's block for variable \(i\), and let \(t_i\) be its \((r+1)\)-st occurrence. Thus \(t_i>\max B_i\). Use the extended intervals \([\min B_i,t_i]\). If we keep a disjoint family of these intervals, the new occurrence appends to its own variable's block in the last scan of the restricted schedule. All earlier scans still precede the last one.

Alternatively, keep intervals sharing a point \(u\). At most one original block interval \([\min B_i,\max B_i]\) contains \(u\), since those intervals are disjoint. Remove that variable if present. Each other retained block ends before \(u\), because its extended interval starts at or before \(u\). Its new occurrence is at or after \(u\) and joins a new scan after all retained blocks.

If \(\alpha\) is the maximum size of a disjoint extended family, the extended intervals partition into at most \(\alpha\) common-point families. Pick the smallest right endpoint among intervals left, group every remaining interval containing it, and repeat. The intervals supplying the chosen endpoints are pairwise disjoint, since each new one lies strictly after the preceding chosen endpoint. Thus a common-point family has size at least \(\lceil m/\alpha\rceil\), and the two branches retain \(s\ge \max(\alpha,\lceil m/\alpha\rceil-1)\). This entails \(m\le s(s+1)\le 2s^2\). Applying \(s\ge\sqrt{m/2}\) at most \(R-1\) times leaves at least \(L=(2N)^{1/2^{R-1}}/2\) live variables. At each stage the restriction is structural, independent of all bit values.

Fix any values for indices outside \(I\). Each instruction on a fixed index becomes a constant map. Compose constants into adjacent instructions or boundary maps. Within a scan, the occurrences of a live variable are consecutive among the live occurrences, so they combine into a single instruction after absorbing the intervening constants. All composed maps are nondecreasing. The result is at most \(R\) read-once scans, with constants absorbable at their boundaries. The set \(I\) and the scan boundaries work for every assignment to the fixed bits.

The full program's answer can change on a bit flip only if the first scan's output state from its fixed start changes or a later scan's entire map changes. Otherwise each scan receives the same starting state in the two runs and the final mask gives the same value. Hence the total influence of the restricted program is at most
\[
B\sqrt m,\qquad B=(w-1)(1+(R-1)w).
\]
This step permits arbitrary, time-varying transitions on zero and one and all fixed transitions between reads.

For an exact modular predicate \(\phi\) modulo \(p\), fixing outside bits translates the argument to \(\phi\) by a constant. Because the predicate is nonconstant, some adjacent residues \(u,u+1\bmod p\) have different labels. If \(m\ge p\), for any surviving bit \(i\), choose \(p-1\) other live bits. After fixing the rest of the live bits outside \(i\), some assignment of these \(p-1\) bits makes the weight at \(x_i=0\) equal to residue \(u\), since they realize every weight from \(0\) to \(p-1\). This event has conditional probability at least \(2^{-(p-1)}\) and forces a flip of the output at \(i\). Thus the restricted program has influence at least \(2^{-(p-1)}m\).

For parity, let \(g\) be the restricted program's output with values in \(\{-1,1\}\). For each surviving \(i\), averaging over its two values yields
\[
\left|\mathbb E\left[g(X)(-1)^{\sum_{j\in I}X_j}\right]\right|
\le \mathbb E\!\left[\tfrac12|g(X_{i=0})-g(X_{i=1})|\right]
=\operatorname{Inf}_i(g).
\]
Average this inequality over the live bits and use the upper bound \(B\sqrt m\). Averaging over assignments outside \(I\) preserves the same correlation bound because their contribution to parity is just a sign. Prediction advantage is half the signed correlation.

## Query-count and forced-cut consequences

For fixed \(p\) and any fixed \(C>0\), a width-\(w\le(\ln N)^C\) program computing a nonconstant predicate of weight modulo \(p\) needs at least
\[
Q\ \ge\ N\left(\log_2\ln N-\log_2\ln\ln N-O_{C,p}(1)\right)
\]
variable-query instructions. The same conclusion holds for parity with any fixed positive prediction advantage, with the constant also depending on the advantage. To see this assume \(Q/N\le 2\log_2\ln N\), since larger query counts satisfy the claim. Take \(\delta=1/\ln\ln N\) and \(R=\lceil (1+\delta)Q/N\rceil=Q/N+O(1)\). By counting occurrences, at least \(N\delta/(1+\delta)\) variables have count at most \(R\). Restrict to these \(N_0\) variables by fixing the others and apply the theorem. For approximate parity, the restriction can be chosen with advantage at least the original advantage, by averaging signed parity correlations. Write \(L_0=(2N_0)^{1/2^{R-1}}/2\). If \(L_0<p\), this inequality itself implies the lower bound on \(R\). Otherwise, for exact modular weight the theorem gives
\[
\frac{\ln(2N_0)}{2^R}
\le (p-1)\ln 2+\tfrac12\ln 2+\ln R+2\ln w=O_{C,p}(\ln\ln N).
\]
For approximate parity the first summand is replaced by the logarithm of the reciprocal of twice the advantage. Since \(\ln N_0\ge (\ln N)/2\) for large \(N\), solving gives the claimed query count.

For a fixed forced cut probe, the suffix trajectory from the probe determines the forced label via its fixed terminal forbidden set. If every full ordered product on the original \(M\)-point chain has rank at least \(M-h\), displacement bounds for contiguous products confine the suffix trajectories to an interval of width at most \(2h+1\) around the probe. Clamp each suffix letter to this interval. Clamping preserves the actual trajectories, nondecreasing order, the input-oblivious occurrence schedule and the single-bit query model. Apply the theorem with \(w\le 2h+1\). Thus bounded-read ordered forced cuts for exact modular weight need polynomial defect for fixed \(R,p\); polylogarithmic defect needs \(\Omega(N\ln\ln N)\) single-bit query instructions in the suffix alone.

## Relation to earlier results

Cai and Lipton extract scans sharing a common index order up to reversal. Our interval extraction lets the order vary across scans. This weaker requirement suffices for the influence proof and gives the bound above on the surviving set. Barrington and Straubing follow the common-order extraction by a finite-monoid Ramsey argument. Their Theorem 1.1 gives an \(\Omega(N\log\log N)\) length lower bound for modular weight over any fixed finite aperiodic monoid. In the ordered-state model the estimate above keeps explicit dependence on width, allowing width to grow with \(N\). The proof after the restriction uses the nesting of threshold pullbacks in a total order. It bounds average parity correlation and gives a polynomial-width lower bound at fixed read count. [Cai–Lipton, Section 5](https://www.cs.umd.edu/~gasarch/TOPICS/ramsey/CaiLipton.pdf#page=7), [Barrington–Straubing, Theorem 1.1 and Sections 3–4](https://www.cs.umd.edu/~gasarch/TOPICS/ramsey/superlinearbp.pdf)

Doron, Meka, Reingold, Tal and Vadhan study the same state-monotone model, including arbitrary read-once variable order. Their results relate constant-width polynomial-size monotone programs to \(\mathsf{AC^0}\) and give pseudorandom generators for monotone read-once scans. Steinberger's influence bound for read-once programs assumes monotonicity of the computed Boolean function as a function of its input bits. Here a threshold predicate of the ending state can have either derivative sign for each bit, depending on the fixed later bits. [Doron–Meka–Reingold–Tal–Vadhan](https://eccc.weizmann.ac.il/report/2021/018/), [Steinberger, Theorem 2](https://doi.org/10.1109/CCC.2013.33)

Lean checks the finite-cube orthogonality step for arbitrary real suffix-dependent coefficients. The nesting argument, influence bounds, and width tradeoff are proved in the text. [Lean](SuffixMartingale.lean) · [Axiom audit](suffix-martingale-audit.log) The argument uses the single-bit, input-oblivious instruction model. Arbitrary polynomial-length word models with unbounded repetitions or instructions depending on several bits are outside the bound.
