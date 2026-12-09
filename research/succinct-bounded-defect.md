# Succinct forced cuts with polynomial absolute defect

The instance gives \(N,T,F\), a largest start \(s_0\), a probe \((t,a)\), and a polynomial-time evaluator for a nondecreasing nonexpansive letter \(f_i(x)\) on binary addresses and states, such as a Boolean circuit. The word is promised safe, the probe forced, and the full product of rank at least two. A public \(H\) bounds the absolute defect \(N+1-\operatorname{rank}(f_T\circ\cdots\circ f_1)\).

**Theorem.** If \(N\ge5H\) and \(H\le p(n)\) for a fixed polynomial in instance length \(n\), there are GapP functions \(G_0,G_1\) nonnegative on the promise, with \(G_b>0\) exactly when the forced label is \(b\). This puts the problem in promise-PP and makes either label the zero set of another GapP function on the promise. With unrestricted absolute defect the [same problem is PSPACE-complete even at any fixed retained rank fraction below one](nonexpansive-quantifier-clock.md).

Safety and forcing give label one exactly when \(f_{1:t}(s_0)\ge a\), or equivalently when \(f_{t+1:T}(a)<F\). Displacement at most \(H\) determines the bit outright if \(s_0-H\ge a\) or \(s_0+H<a\). Otherwise \(|a-s_0|\le H\). If both \(s_0,a\ge2H\), anchor at \(z=H\), below both the prefix path from \(s_0\) and suffix path from \(a\). Otherwise both start below \(3H\) and \(z=N-H\) is above both paths. Downward corrections certify the suffix inequality for one and the prefix inequality for zero. Upward corrections certify the prefix inequality for one and suffix inequality for zero.

The [correction-cover lemma](nonexpansive-read-horizon.md) bounds each anchor sum \(P_i=\sum_{j\le i}(f_j(z)-z)\) by \(2H\) in magnitude. A witness lists at most \(H\) increasing addresses and increasing correction amounts in \(1,\ldots,H\). A jump compares \(P_{i-1}\) to a cutoff, found by binary search in the monotone displacement \(f_i(x)-x\). Clamp cutoffs outside the possible range of the anchor sums. A final comparison checks the endpoint. Thus each integer score lies in \([-4H-1,4H+1]\). Skipping updates gives a lower bound on the monotone correction, and the actual strict updates give completeness. [Lean correction trace](SparseCorrectionCover.lean)

Each \(P_i\) is in GapP by summing signed polynomial-time integers over binary addresses. The cutoffs take polynomial time to compute, so every comparison score \(q\) is in GapP. On a polynomial-size integer spectrum \(S\), a test with passing levels \(A\subseteq S\) lifts to the flag
\[
 K(q)=\sum_{v\in A}\left(\prod_{u\in S\setminus\{v\}}(q-u)\right)^2 .
\]
It is positive precisely on passing levels in \(S\). Multiply the flags for each certificate, then sum over all its polynomial-length encodings with malformed encodings contributing zero. GapP is closed under polynomial-length products and sums over such encodings. The resulting \(G_b\) is positive exactly when a certificate for \(b\) exists, so \(G_1-G_0>0\) decides the label. [Lean spectral flag](SparseCorrectionCover.lean) · [Fenner, Fortnow and Kurtz, GapP closure](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)

## FewP on one graph for each input length

Let a polynomial-time verifier use \(q(n)\) witness bits and have at most \(h(n)\) accepting witnesses per input, with \(h\) polynomial. Put \(e(x)\le h(n)\) for the acceptance count. For each \(x\in\{0,1\}^n\), scan the public witness addresses twice. An accepting witness prescribes a saturated down shift in the prefix and a saturated up shift in the suffix. Other slots are identity. The block is \(v\mapsto\max(v,e(x))\). Concatenate all input blocks. The full product has defect \(\max_x e(x)\le h(n)\). The decoder splits its address into the input block, scan choice and candidate witness.

Take start \(a\ge h(n)\) with \(a+h(n)\le N\) and forbid \([a+1,N]\). The start is \(a-e(x)\) at block \(x\)'s midpoint and returns to \(a\). If \(e(x)=0\), the probe at midpoint state \(a\) is reached. Otherwise the suffix takes the probe to \(a+e(x)\), where it remains through the later blocks, so it is forbidden. This gives FewP-hardness for the zero-label question with a shared graph and polynomial defect.

For label one on yes inputs, use up then down and a start interval \([a-h(n)+1,a]\) with \(h(n)\ge1\). Each block is \(v\mapsto\min(v,N-e(x))\). Choose \(a+h(n)+1\le N\), so full blocks fix every tracked start and the probe state \(a+1\). At a successful block that probe is reachable at the midpoint. At a block with \(e(x)=0\) it ends at the forbidden threshold \(a+1\). The actual starts finish at or below \(a\) on every input. One can put \(a\) well inside the chain and maintain \(N\ge5h(n)\).

The counting upper bound uses absolute defect. In the PSPACE construction a fixed fraction of states can survive while the absolute defect is exponential.
