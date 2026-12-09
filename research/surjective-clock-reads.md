# A read lower bound on one-hot surjectivity inputs

Consider a safe fixed-probe clock of two saturated unit shifts with horizon \(T\), chain top as its only terminal forbidden state, and product rank at least two. Its nonempty start set and probe are fixed before the input. At any one address the decoder uses at most \(d\) adaptive raw-bit reads. Require the probe to be forced to distinguish inputs with an empty row from those without one. Both probe polarities are allowed. All the semantic requirements may be promised only on the raw matrices below.

For integers \(m\ge1\) and \(k\ge2\), the physical matrix has \(2m\) rows and \(B=m(k+1)\) columns. Every column has exactly one one, and each row has at most \(k+1\) ones. Thus the no-empty-row condition is exactly surjectivity in the one-hot representation of a function from the column indices to the row indices. If \(k=\lfloor(\log_2m)/4\rfloor\), then every horizon bounded by \((2mB)^C\) for a fixed \(C\) requires
\[
d=\Omega_C(B).
\]
The state width is arbitrary. Reading a full physical row permits a clock of length \(O(m)\) meeting the rank and safety requirements on the full cube. [Whole-row construction](ordered-clock-linear-nof.md#reading-a-whole-row-allows-linear-clocks)

## A promise-preserving lift

The logical matrix \(Y\) has \(m\) rows and \(k\) columns. Pair the physical rows as \(i^+,i^-\) for \(i\in[m]\). The first \(mk\) physical columns are indexed by \((g,s)\in[k]\times[m]\), and the remaining \(m\) columns are anchors. Draw independent uniform permutations \(\pi_g\) of \([m]\). In column \((g,\pi_g(i))\), put \(Y_{ig}\) at row \(i^+\) and \(1-Y_{ig}\) at row \(i^-\), with all other entries zero. Anchor \(i\) marks \(i^-\). Every physical column has exactly one mark. A dummy row \(i^-\) is always nonempty, and real row \(i^+\) is nonempty exactly when logical row \(i\) is nonempty. This holds for every \(Y\) and every permutation, including the negative inputs. The pair order, anchors and groups are fixed across all inputs, and the permutations are independent of the logical input distribution.

Lean checks uniqueness of the column mark, equivalence of the two no-empty predicates, and that an unmatched query returns zero. [Lean](SurjectivePairedLift.lean) · [Axiom audit](surjective-paired-lift-audit.log)

For a fixed draw of the permutations, a query to an anchor or to an unmatched cell \((i^\pm,(g,s))\) with \(s\ne\pi_g(i)\) depends on no logical input. A matched query reads \(Y_{ig}\) or its complement. Thus a full raw query trace that omits matches in group \(g\) is visible to logical NOF player \(g\). This distinguishability statement uses individual bits in the one-hot representation. A query returning the output row index of a column is a different interface.

## Reading all groups under hidden permutations

Fix the logical input \(Y\) and an original deterministic depth-\(d\) raw query tree. In an auxiliary analysis of its run, reveal whether each queried cell \((i^\pm,(g,s))\) is matched to \(\pi_g(i)\), even when its bit is zero. The original decoder receives only raw bit replies. Its choices remain deterministic given the extended analysis history: on an unmatched cell the bit is zero, and on a match the bit is determined by \(Y\) and the selected real or dummy row.

Condition on a feasible extended history. The posterior permutations remain independent across groups and uniform subject to the match and nonmatch constraints already revealed in their respective groups. Indeed, for a fixed history the adaptive query choices add no constraints beyond the match replies and fixed \(Y\), since those replies reconstruct the raw answers. Before the first match in group \(g\), its first \(j-1\) queries have given at most \(j-1\) forbidden edges of the form \(\pi_g(i)\ne s\). Repeating a coordinate, or querying its paired cell in the other physical row, only repeats the same edge. For \(j\le m\), the true conditional probability \(p\) of finding a match on its \(j\)-th query is at most
\[
\frac{\Pr[\pi_g(i)=s]}{\Pr[\text{prior forbidden edges are avoided}]}
\ \le\ \frac{1/m}{1-(j-1)/m}
\ =\frac1{m-j+1}.
\tag{1}
\]
The numerator and denominator here are before conditioning on the constraints of group \(g\). The denominator is bounded by the union bound, and all other groups' constraints factor out.

Here is an online domination argument that permits arbitrary interleaving. Use independent uniforms \(V_{g,j}\) on \([0,1]\) to simulate match replies. In group \(g\), on query number \(j\), return matched exactly when \(V_{g,j}\) falls below its exact conditional match probability. The sequential conditional probabilities generate the same extended transcript distribution as the permutations. In particular the next uniform is fresh, even for an adaptively selected group. Define an independent deadline for each group using the same uniforms:
\[
 J_g=\min\{j\le m:V_{g,j}\le 1/(m-j+1)\}.
\]
The deadline is uniform on \([m]\), by telescoping the successive no-match probabilities. If the first actual match occurs before or at query \(m\), (1) gives \(J_g\) at most its query index in that group. A first match after query \(m\) also obeys that inequality since \(J_g\le m\) surely. Hence a raw run with a match in **every** group uses at least \(\sum_gJ_g\) queries. Anchor queries do not go to any group and cannot lower this requirement. Counting positive integer \(k\)-tuples with sum at most \(d\) gives, for every fixed \(Y\),
\[
\Pr_\pi[\text{all \(k\) groups matched on the run}]
\ \le\ \Pr[\textstyle\sum_gJ_g\le d]
\ \le\ \frac{\binom d k}{m^k}
\ \le\ \left(\frac{e\,d}{mk}\right)^k .
\tag{2}
\]

## From monotone truncation to the clock bound

Use the balanced disjointness law on \(w=\lfloor m/\ell\rfloor\) independent logical blocks of length \(\ell=16(2^{k-1}-1)^2\), padding remaining logical rows by fixed nonempty rows. Its signed measure \(\xi\), with product block sign oriented to be positive on the logical all-nonempty event, has mass \(2^{-w}\) on that event and cylinder discrepancy at most \(4^{-w}\). [Rao and Yehudayoff, Appendix B, (8)](https://homes.cs.washington.edu/~anuprao/pubs/DiscrepancyProof.pdf#page=12)

The rank-two clipping rules, applied pointwise on the promised matrices, give a cover of the no-empty inputs by at most \(T+1\) sound certificates of at most two strict comparisons. A comparison is an integer offset plus a signed sum of letters. Fix the permutations for the rest of this paragraph. For each signed letter term in each comparison, stop its query tree just before the first matching query of the final unvisited logical group. In a stopped run replace that signed term by \(-1\). This can only decrease the comparison, so soundness on the lifted logical cube is preserved. Each leaf of this truncated tree omits matching queries in at least one group. Its indicator belongs to that player's NOF view. At a letter address at most one leaf is active on an input. Assigning leaves to their respective players consequently obtains local integer subtotals bounded in magnitude by \(T\), apart from the public offset which can be clipped to \([-T,T+1]\). The exact-sum Fourier or digit-witness bound therefore gives conditional mass at most \(4^k(1+H_{2T+1})^2 2^{-w}\) for each truncated sound certificate, where \(H_L\) is the \(L\)-th harmonic number. [Clipping and both covers](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds) · [Local phase bound](mixed-threshold-support.md#correlation-with-a-fixed-hidden-support)

If no original letter run on a positive input matches all groups, every truncated score agrees with its original score. This agreement only needs one union bound over addresses, since changing the sign of a letter output does not change its query trace. Average the conditional cover argument over independent hidden permutations. Since (2) holds pointwise for each logical input, the error estimate here is conditional on logical positives without dividing it by their small unconditional probability \(2^{-w}\). We obtain
\[
 1\ \le\ 
 T\frac{\binom d k}{m^k}
 +(T+1)4^k(1+H_{2T+1})^2 2^{-w}.
\tag{3}
\]
In the suffix polarity \(T\) can be replaced throughout by the suffix length.

For the stated \(k=\lfloor(\log_2m)/4\rfloor\), there are \(w=\Omega(\sqrt m)\) balanced blocks. For polynomial \(T\) the second term of (3) tends to zero. Also \(B/(mk)=1+1/k\le3/2\), \(k\ge(\log_2m)/5\) eventually, and \(T\le m^{3C}\) for large \(m\). For example, if \(d\le(2/(3e))\,2^{-(16C+10)} B\), the first term of (3) is at most \(m^{3C-(16C+10)/5}\), which tends to zero. Thus \(d=\Omega_C(B)\).

## Extension to polynomial column surplus

For \(R\) physical rows and \(B\) columns, let \(E=B-R\). Fix constants \(\beta>0\) and \(A,C\ge1\), and assume \(E\ge R^\beta\), \(B\le R^A\) and \(T\le(RB)^C\). Then the lower bound under the one-hot column promise is \(d=\Omega_{\beta,A,C}(E)\). In particular any constant column-to-row ratio strictly above one still requires \(\Omega(B)\) adaptive raw reads.

First, a filler version of the lift permits each group to have \(t=mq\) slots with \(q\ge1\). Draw a uniform shuffle of \(q\) tokens of each row label \(i\in[m]\) in each group. Independently for each label choose one of its slots as dynamic, uniformly among those \(q\). At that slot place the same \((Y_{ig},1-Y_{ig})\) pair as above. Every filler slot for label \(i\) marks its dummy row \(i^-\). All properties of the one-hot promise and logical no-empty equivalence persist. An active match now means that the slot is dynamic and that the queried pair has its label. A fixed shuffle and dynamic placement, made public in the NOF proof, still ensure visibility of any path that misses such matches for one group. The monotone truncation therefore applies without change.

### First hit with repeated labels

For one group augment the query reply by revealing whether its slot has the guessed row label, and, if so, whether it is dynamic. This allows simulating the genuine raw-bit reply for any fixed logical input. To bound the probability of seeing a dynamic slot in \(b\le t/2\) group queries, first run the rule on a baseline in which all matching replies announce fillers. The actual and baseline runs agree through the query position of the first dynamic match, if any. Conditional on the label shuffle, a successful dynamic match is possible only if one of the distinct matching slots in the baseline is dynamic. If the baseline finds \(Z\) distinct matching slots in \(b\) queries, the conditional probability of such an encounter is at most \(Z/q\) by a union bound over slots. The baseline is independent of the dynamic choices.

To bound \(Z\), prescribe the query positions of the first \(s\) discoveries of a slot's correct label. These positions determine the baseline prefix through the \(s\)-th discovery. A query to a slot whose label is already known is answered from previously revealed information. At any other slot the reply is negative except at one of the specified positions. Therefore any prescribed sequence that occurs requires \(s\) distinct slots to have specified labels. In the uniform label shuffle this has probability at most \((q/(t-s+1))^s\le (2/m)^s\), by exposing the labels of those \(s\) slots in that order. Hence
\[
 \Pr[Z\ge s]\ \le\ \binom b s(2/m)^s,\qquad
 \mathbb E Z\ \le\ 16b/m .
\]
For the expectation, set \(\lambda=2b/m\). If \(\lambda\le1\), the sum of the nonzero tail bounds is at most \(e^\lambda-1\le2\lambda\). If \(\lambda>1\), the tail bounds are at most \(2^{-s}\) past \(s\ge 2e\lambda\), so summation gives at most \(2e\lambda+2\le8\lambda\). Thus a \(b\)-query procedure hits the dynamic part with probability at most \(16b/t\).

### Arbitrarily interleaved queries

Fix a set of groups \(J\). The probability of a dynamic hit within the first \(b\) queries of each group in \(J\) is at most \((16b/t)^{|J|}\). One way to prove this is to track the product of the optimal remaining hit probabilities in the groups of \(J\) with their respective remaining local budgets. A group already hit has value one and a group exhausted without a hit has value zero. Conditional on an adaptive transcript the latent group instances stay independent, as conditioning fixes only their respective query outcomes. Thus a query affects exactly one factor, and its conditional expected new value cannot exceed its previous optimal value. At the end the product is at least the indicator of hitting every required group within budget. This is the fixed local budget version of the product argument, using the same posterior factorization as Drucker's lemma. [Drucker, Lemma 3.2 and its use](https://people.csail.mit.edu/andyd/SDPT.pdf#page=12)

If a letter hits every group within total budget \(d\), at least \(\lceil k/2\rceil\) groups must be hit within \(b=\lfloor 2d/k\rfloor\) local queries. For \(d/(kt)\le 1/32\) the bound on \(b\) is at most \(t/2\). A union bound over the group sets gives
\[
 \Pr[\text{all groups hit}]\le 2^k\left(\frac{32d}{kt}\right)^{k/2},
\tag{4}
\]
with zero probability when \(b=0\). Use (4) instead of the exact composition bound in (3).

Finally let \(k=\lfloor\log_2(\min\{R,E\})/4\rfloor\) and
\[
 m=\min\left\{\left\lfloor\frac R2\right\rfloor,\left\lfloor\frac{E}{k-1}\right\rfloor\right\},
 \qquad q=\left\lfloor\frac{E+m}{km}\right\rfloor .
\]
For large \(R\) these satisfy \(k\ge2,\ m\ge1,\ q\ge1\). Make the \(2m\)-row lift with \(t=mq\) slots per group. Pad by \(R-2m\) anchored rows and their respective fixed anchor columns, and finally fill any remaining columns by marking one fixed dummy row. The number of columns before the last padding is \(R-m+kt\le B\), and \(kt\ge(E+m)/2\ge E/2\). The padding costs no dynamic queries and keeps surjectivity equivalent to logical no-empty. The original composition of balanced NOF blocks has \(w=\Omega(\sqrt{\min\{R,E\}}/\log R)\), so the second term of (3) tends to zero at any fixed polynomial horizon. Since \(k=\Omega_\beta(\log R)\), for \(d\le c_{\beta,A,C} kt\) with a sufficiently small constant, \(T\) times (4) tends to zero as well. This proves \(d=\Omega_{\beta,A,C}(E)\).

The surplus dependence is meaningful. On square one-hot matrices surjectivity is equivalent to no row collision, and the degree-two test \(1-\sum_i\sum_{j<j'} X_{ij}X_{ij'}>0\) is exact on that promise. Together with the usual row-empty tests it compiles into a polynomial-length clock with two reads using the same safe rank-two comparison construction. [Clock compilation](threshold-cover-clock-converse.md)
