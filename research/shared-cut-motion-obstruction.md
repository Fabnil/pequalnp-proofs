# Raw-read bounds for adaptive queries to shared cuts

Let \(X\) be a raw \(m\times B\) Boolean table and \(b_i=\bigvee_j X_{ij}\). An extractor given a row address \(i\) may make \(Q\) direct raw reads and \(P\) adaptive label queries to coherent cuts of shared deterministic layered graphs. One cut per graph is used consistently for all row addresses. The guarantee is against every choice of cuts.

Each graph is on a chain \(0,\ldots,N\), with one start, an arbitrary forbidden terminal set and a binary horizon at most \(T\). All graphs are safe and their full products have absolute rank defect at most \(H\) on every raw table. For each graph require one of the following models.

- Each letter is a clipped translation \(v\mapsto\min(u,\max(l,v+c))\). Its displacement \(c\) at a fixed address takes at most \(d\) raw reads. The full product has rank at least two.
- Each letter is nondecreasing and nonexpansive, and \(N\ge2H\). Evaluation at the single public state \(H\) at each address takes at most \(d\) raw reads.

The start, width, horizon and indexed algorithms are chosen before the row address is supplied. They may depend on common random coins and a shared preprocessing stage with \(q_0\) raw reads. The indexed algorithms may read the raw table, and the forbidden predicate may depend on that table. The extractor accesses the raw entries through its counted direct reads and the supplied cut labels.

Set \(R=Q+4Hd^3P\). For a menu of \(K\) common graphs put \(s=KH(\lceil\log_2(T+1)\rceil+1)\). With separate caps \(H_j,T_j\), one can sum the individual graph bounds.

**Theorem.** Exact decision of every \(b_i\) implies
\[
(m-s)\ln 2\le \frac{q_0+mR}{B}.
\]
If for every \(X,i\) the correctness probability is at least \(2/3\), and every random tape satisfies the same graph promises and resource caps, then
\[
\frac{m}{72}\le s\ln 2+\frac{q_0+mR}{B}+\ln 5.
\]
In particular \(m=B=2^n\) excludes polynomial \(P,Q,d,H,K,q_0,\log(T+1)\) in the raw address length. A witness search procedure with the same correctness guarantee would give decision by checking the returned column with one more read.

For either statement it suffices that the graph promises hold on tables with at most \(m+d(4Hd^2+1)\) marks, and that readout is correct on the table family with at most one mark in each row. One can also select \(m\) rows from a larger raw table and fix all other bits to zero. This allows the complete lower-bound test to use polynomially many marked cells by selecting a polynomial-size row set after the resource caps are fixed.

## A legal cut determined by a score and a few events

Use the forward cut containing exactly the actual vertex at each layer. Safety makes it a coherent cut for any terminal forbidden set.

For clipped translations, let \(A_t\) be the sum of the \(c\)'s through layer \(t\), with \(A_0=0\). Subtracting \(A_t\) from the state turns each step into projection onto the shifted window \([l_t-A_t,u_t-A_t]\). Include the initial window \([0,N]\). When the running intersection first becomes empty the projected image collapses to a singleton. The final rank promise excludes this. In shifted coordinates the final image is the full intersection \([L,U]\), with \(U-L\ge N-H\). Every shifted physical domain \([-A_t,N-A_t]\) contains it. Thus \(A_t\in[-L,N-U]\subseteq[-H,H]\). Let \(e\) be the closest point of \([L,U]\) to the initial state \(a\). Every projection moves the shifted actual state towards \(e\) without crossing it. Its total variation is at most \(|e-a|\le H\). [Clip composition and rank](clipped-rank-defect-horizon.md)

For arbitrary nonexpansive letters in the wide regime, let \([l_t,u_t]\) be the prefix image, an integer interval since adjacent increases are zero or one. Its width never increases and \(u_t-l_t\ge N-H\), so \(l_t\le H\le u_t\). Use
\[
A_t=\sum_{j<t}\big(f_j(H)-H\big),\qquad
D_t=(u_t-l_t)-(u_{t+1}-l_{t+1}).
\]
The function \(f_t(v)-v\) is nonincreasing, and its spread on \([l_t,u_t]\) is \(D_t\). For the actual trajectory \(a_t\), each change of \(a_t-A_t\) has magnitude at most \(D_t\), so total variation is at most \(H\). For the lower trajectory \(l_t\), the correction \(l_t-A_t\) increases from zero by at most \(H\) because the same local bound holds with nonnegative sign. Since \(l_t\in[0,H]\), \(A_t\in[-H,H]\). [Lean](SharedCutMotion.lean) · [Axiom audit](shared-cut-motion-audit.log)

In both cases encode \(a_t-A_t\) using \(H\) slots. Each stores the layer of a unit change and its sign, with time zero used as padding. Multiple units at the same layer use repeated timestamps. The correction starts at \(a\). This costs the stated \(s\) bits for the menu. Even incorrect advice gives label replies by testing equality to \(A_t\) plus the advice correction. Append arbitrary default outputs to any inconsistent transcript, and truncate at the extractor's budgets if it exceeds them on such a transcript. This gives a total query simulator on the sparse source promise. It may take unbounded time to choose its decision trees.

## Evaluating bounded integer scores

Expanding a depth-\(d\) read tree into its leaf indicators gives degree at most \(d\). Adding local displacement polynomials leaves this degree bound unchanged, so each fixed \(A_t\) is an integer degree-\(d\) score.

Fix a true input and pairwise disjoint blocks whose individual flips change a score in \([-H,H]\). For the blocks that increase it, set each block toggle independently with probability \(p\) and take the expected score. Identifying bits with a shared toggle, possibly complemented, cannot raise multilinear degree. The resulting univariate polynomial has degree at most \(d\) and lies in \([-H,H]\) throughout \([0,1]\). Its derivative at zero is the sum of the individual increases. Markov's inequality bounds its absolute value by \(2Hd^2\), so at most that many blocks increase the score. Apply the same argument to the decreases.

To evaluate a score, query all variables of a maximum-degree monomial of the currently restricted polynomial and repeat if the result is nonconstant. Fixing the variables outside such a monomial to their true values leaves its nonzero coefficient intact. Some flip within its variables therefore changes the score. The query rounds give disjoint sensitive blocks and there are at most \(4Hd^2\) of them, each with at most \(d\) new reads. For the compact promise use the first \(4Hd^2+1\) rounds: all combinations of their block toggles add at most \(d(4Hd^2+1)\) marks to the true sparse input. Markov's bound still applies and rules out that many rounds. The simulator may truncate after its budget on nonpromised inputs. This is the integer-valued version of the degree and maxonomial arguments. [Nisan–Szegedy](https://doi.org/10.1007/BF01263419) · [Midrijanis](https://arxiv.org/abs/quant-ph/0403168)

If there is preprocessing, first reproduce its \(q_0\) shared reads. Its transcript fixes the common parameters and restricts the raw cube by those reply bits. The score argument proceeds on that restricted cube, with sensitive blocks in the remaining coordinates.

## Recovering many independent bits

In each row independently choose a fair bit \(b_i\) and a uniform column \(j_i\). The row is empty if \(b_i=0\) and has its sole mark at \(j_i\) otherwise. Fix the common coins, any private coins per row, and an advice string. Run all \(m\) decoders in succession, replacing cut reads by the score simulation. This gives one deterministic algorithm with at most \(L=q_0+mR\) raw reads. Suppress repeated reads and reads to any row whose mark was already found. Pad the prefix-free leaf transcripts to length \(L\) with zeros, which keeps their codes distinct.

A leaf with \(h\) positive replies fixes \(h\) distinct marker columns. Its probability conditional on any row-bit vector is at most \(B^{-h}\). Its exact success mass is therefore at most \(2^{-m}B^{-h}\). For agreement on at least \((1/2+\delta)m\) bits, replace \(2^{-m}\) by the fair-coin upper tail \(p_\delta=\Pr[\operatorname{Bin}(m,1/2)\ge(1/2+\delta)m]\). At most \(\binom Lh\) leaves have \(h\) positives. The corresponding total success bounds are
\[
2^{-m}(1+1/B)^L,\qquad p_\delta(1+1/B)^L.
\]
Take the union over at most \(2^s\) advice strings, since the real forward cut always has such advice. For exact readout this union succeeds on every input of the distribution. For bounded error, expected agreement over inputs and coins is at least \(2/3\). Hence agreement at least \(7/12\) has probability at least \(1/5\). Use \(p_{1/12}\le\exp(-m/72)\) and the union bound for each fixed tape.

## One oracle separating the uniform compiler model

There is a single oracle \(A\) such that \(L^A=\{x:\exists y\in\{0,1\}^{|x|},\ xy\in A\}\) has no uniform polynomial-resource compiler and extractor of the stated kind, even with bounded error and an all-tapes graph promise. Enumerate candidate machine pairs together with explicit polynomial bounds. These bounds include the bit lengths of all public states and layer addresses, the time to evaluate each indexed letter and the forbidden predicate, the extraction resources, and the random tape lengths. They bound every oracle query length used by a candidate on size \(n\).

For one candidate choose \(n\) so large that length \(2n\) was never fixed in a previous stage and the theorem's inequality fails for \(m=B=2^n\) at the candidate's resource bounds. Fix all other as-yet-unassigned oracle cells up to the current query-length bound to zero. Vary just the \(2n\)-bit slice. If any slice table and tape makes the graph promises fail, permanently choose that table. If the promises always hold, the theorem produces a table and a row on which readout fails with the forward cuts. Fix that table instead. In either case all the observed behavior depends only on oracle cells now fixed. Repeating the construction gives one oracle for all candidates. The source language is in \(\mathsf{NP}^A\) using one oracle query after guessing \(y\).

## Scope and counterexamples

A good Gray seed can depend on the raw table, and bad seeds can break the rank bound. This is how the [quantified Gray construction](quantified-gray-shift-cuts.md) avoids the obstruction. A separately chosen graph per query input can use its permitted boundary motion to encode that input's answer even on an arbitrarily wide chain with clipped translations and one forbidden interior state. The [interior taboo example](adaptive-clipped-oracle-obstruction.md#necessity-of-the-model-assumptions) gives an explicit OR readout. It uses different words for different inputs as opposed to one common graph for all row addresses.

The wide-chain assumption for arbitrary nonexpansive letters is needed for the reference-state proof. On states \(0,1,2,3\), repeat the map \((0,1,1,1)\) if a raw bit is zero and \((2,2,2,3)\) if it is one. All nonempty prefixes have rank two, with images respectively \([0,1]\) and \([2,3]\). For every fixed reference state one of the words has a nonzero displacement there at every layer. The actual trajectories here are easy. A different simulation for narrow nonexpansive words is an open direction. Four-state saturated shifts are covered by the clipped-translation part.

Lean checks the wide-chain drift and total-variation argument. The degree simulation and direct-product count are proved above. The bound rules out black-box reductions using raw value access. A compiler using the structure of a compact matrix is outside this model.
