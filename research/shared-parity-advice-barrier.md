# A shared-clock parity lower bound for nonexpansive ordered cuts

Let the raw input consist of \(R\) disjoint rows of \(B\) Boolean flags. On every raw table \(\xi\), a fixed graph construction gives a word \(f_1^\xi,\ldots,f_T^\xi\) of nondecreasing nonexpansive maps of the integer chain \(\{0,\ldots,N\}\), of total defect at most \(H\), where \(N\ge 2H\). The chain, horizon, start set and \(R\) probe vertices are fixed before the raw table is read. The set of reachable vertices is the canonical cut whenever the graph is safe. Put \(z=H\) and assume that, at each fixed clock index \(j\), the single value \(f_j^\xi(z)\) is computed by a raw query decision tree of depth at most \(D\). The other entries of the letter can be arbitrary functions of \(\xi\).

Write \(S(\xi)\) for the fraction of probes where the canonical reachable label equals the parity of the associated row. Set
\[
 a=\lceil\log_2(H+1)\rceil+
 H\bigl(\lceil\log_2\max(2,N)\rceil+\lceil\log_2(T+1)\rceil+
 \lceil\log_2(H+1)\rceil\bigr).
\]
If \(B>2HD\), uniform independent raw flags give
\[
 \Pr[S=1]\le 2^{a-R},\qquad
 \Pr[S\ge 1/2+\eta]\le 2^a\exp(-2\eta^2 R)\quad(\eta\ge0).
\]
In particular, when the graph is safe on every table and each probe is forced to its row parity in every coherent cut, one must have \(a\ge R\).

## Bounded-degree synthetic reachability

For each input table and prefix \(P_t=f_t\circ\cdots\circ f_1\), record each original chain edge \((e,e+1)\) that is collapsed by \(P_T\), the first loss time \(u\), and \(P_u(0)\). There are at most \(H\) such edges. Each origin is at most \(H\) by the displacement bound for ordered maps of rank defect at most \(H\). These records, padded to \(H\) entries and preceded by their count, use at most \(a\) bits. A nonexpansive prefix has consecutive differences zero or one, so the records through \(u\) determine
\[
 P_u(x)=P_u(0)+x-\#\{e<x:\text{the loss time of }e\text{ is at most }u\}.
\]
The last loss time \(u\le t\), or \(u=0\) for the identity, suffices to reconstruct \(P_t\). Every image is a contiguous interval containing \(z\), and each letter after \(u\) translates its current image because no further rank is lost. Thus \(P_t(x)=P_u(x)+W_{u,t}\), where \(W_{u,t}=\sum_{u<j\le t}(f_j(z)-z)\). [Rank-loss advice and translation](absolute-defect-cut-advice.md)

For any fixed interval \((u,t]\), including intervals containing losses, the integer \(W_{u,t}\) belongs to \([-H,H]\) on the entire raw cube. In fact start two trajectories at \(0,N\) at time \(u\); their intermediate image intervals contain \(z\), since every contiguous subproduct has defect at most \(H\). For a nonexpansive map \(f\) the displacement \(f(v)-v\) is nonincreasing in \(v\). The lower and upper endpoint displacements therefore bound each anchor displacement, and the endpoint sums telescope to values in \([-H,H]\). Because every anchor value has a depth-\(D\) decision tree, \(W_{u,t}\) has real multilinear degree at most \(D\).

Fix a candidate advice string \(\alpha\), which may be incorrect. For a probe \((t,v)\), recover \(u\) from that string and compute the synthetic \(P_u\) by the displayed formula. For each \(s\in[-H,H]\), set the constant \(b_s\in\{0,1\}\) to one if there exists an allowed start \(x\) with \(P_u(x)+s=v\) under this synthetic map. With malformed advice choose the constant zero output. Otherwise the synthetic label is
\[
 \sum_{s=-H}^H b_s
     \prod_{\substack{j=-H\\j\ne s}}^H \frac{W_{u,t}-j}{s-j}.
\]
Its degree is at most \(2HD\), and exactly one summand's indicator equals one for every raw table. It is thus Boolean even on raw tables for which the candidate advice is wrong. It agrees with the canonical label whenever \(\alpha\) is the actual advice. There is no efficiency claim for constructing this real polynomial or recognizing correct advice.

## Exact joint moments and the clock bound

For a fixed candidate advice \(\alpha\), let \(C_i^\alpha(\xi)\in\{-1,1\}\) be the sign of the synthetic label on probe \(i\), and let \(\chi_i\) be the parity sign of row \(i\). Each \(C_i^\alpha\) has real degree at most \(2HD\). For any nonempty set \(I\) of probe rows, the degree of \(\prod_{i\in I} C_i^\alpha\) is at most \(2HD|I|\). The parity character \(\prod_{i\in I}\chi_i\) has weight \(B|I|\) because the rows are disjoint. Orthogonality of Boolean cube characters gives
\[
 \mathbb E_\xi\prod_{i\in I}(C_i^\alpha\chi_i)=0.
\]
All nonempty moments of the vector of correctness signs vanish, so it is exactly uniform on \(\{-1,1\}^R\) for each fixed advice. This does not require that the synthetic prediction on a row depends only on that row. Each fixed advice predicts every row with probability \(2^{-R}\) and achieves fraction at least \(1/2+\eta\) with probability at most \(\exp(-2\eta^2R)\). Take a union bound over the at most \(2^a\) candidates, since correct advice for each table gives its actual canonical cut.

For \(R=B=2^q\), with \(H,D,\log(N+1)\) polynomially bounded in \(q\), forcing all parities on every table implies \(H\ge1\) and
\[
 \log_2(T+1)\ \ge\ 2^q/H-O\bigl(\log(N+1)+\log(H+1)\bigr).
\]
The binary clock itself needs exponentially many bits. In contrast, arbitrary nondecreasing letters in the same raw table model can force these labels with defect \(O(q)\), one raw flag query per letter and clock bit length \(O(q)\). To see this, expand each row parity using an alternating Boolean formula with two levels per parity-tree level and an optional final existential sign trace. At a leaf the universal branch bits select one raw flag, and local sign trace checks decide which polarity to test. Apply the quantified scan to the rows with the row index as the high clock field. Each row restores both anchors and has a fixed forced probe, so concatenation yields one safe graph and rank two on every raw table. The lower bound therefore separates nonexpansive from arbitrary nondecreasing letters at small defect in the shared raw input model. [Ordered quantifier compiler](ordered-quantified-probes.md) · [Parity upper bound](modular-ordered-rank-defect.md#a-logarithmic-ordered-upper-bound)

The proof also allows start membership to read the raw table with depth \(D_0\), and each probe address to be chosen adaptively with depth \(D_1\). In the definition of \(b_s\), restrict preimages to the at most \(2H+1\) starts within distance \(H\) of the probe. This restriction preserves correctness for actual advice and makes each synthetic \(b_s\) Boolean with degree at most \((2H+1)D_0\). Choosing the probe with a decision tree adds degree at most \(D_1\), since each leaf selects a fixed-address polynomial multiplied by that leaf's indicator. The moment calculation applies with \(B>2HD+(2H+1)D_0+D_1\). The statement and its quantitative bounds are proved in text.
