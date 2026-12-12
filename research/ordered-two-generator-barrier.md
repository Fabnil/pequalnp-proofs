# Two generators and forced readouts on four ordered states

Let a graph on the ordered states \(0<1<2<3\) be given by a binary horizon \(L\) and an evaluator of the transition indexed by \(i<L\). The evaluator uses at most two fixed nonidentity nondecreasing maps plus identity. The starting state is \(0\), and \(3\) is forbidden at the terminal layer. Throughout this note the trajectory from \(0\) ends below \(3\), and the trajectory from \(3\) ends at \(3\). A coherent cut labels the start one and the forbidden finish zero, and preserves label one on every edge. These assumptions allow either extreme track to move within a block.

Fix independent challenge bits \(v_{uz}\). A reduction reads them through an oracle and may ask for a cut label of any graph described in polynomial time. Its indexed transition evaluator runs in polynomial time and may make adaptive reads of the same challenge bits. It has no access to any higher oracle. The verifier for each relative NP query also has only raw access. The graphs and the read addresses may depend on previous replies, and the reduction must work with any coherent cut of each graph. We allow ordinary \(\mathsf{NP}\) queries relative to the challenge bits as well. The running time and verifier time are measured in the challenge address length, which is logarithmic in the size of its table. Every query reached on a legal input must satisfy the stated endpoint promises.

**Theorem.** Take \(m\) rows with \(4m^2\) bits per row. No such deterministic polynomial-time reduction computes the predicate “some row is all zero,” even if it can change the pair of generators across queries. More quantitatively, expand the elementary \(\mathsf{P}^{\mathsf{NP}}\) cut algorithms given below into their constituent queries. If the expanded depth is \(T\) and each indexed letter or verifier on a fixed witness reads at most \(r\) challenge bits, then \(2\max(1,r)T\ge m\). Unbounded word length is permitted in the degree argument. The binary description and polynomial running time keep the expanded depth and per-step reads polynomial in the clock and challenge address lengths.

The matching three-generator construction is the four-state replay in [the preceding note](ordered-rank-replays.md). Give every row label one and use its challenge bits as the counterexample flags. At the same probe, an empty row makes the start path reach state \(1\); otherwise the suffix starting in state \(1\) reaches \(3\). Every local test reads at most one independent challenge bit. Thus the third nonidentity map changes what a deterministic reduction can prove in this oracle model.

## The top-absorbing pair

Use \(\alpha=0013\) and \(\beta=1233\), where \(abcd\) lists the four outputs of a map in order. A coherent cut accepts precisely the states whose suffix does not end at \(3\). It accepts the start by safety. Evaluation one edge later gives the same terminal state, and the forbidden finish is rejected.

For a queried state \(q\in\{1,2\}\) and a suffix of length \(s\), let \(a_i,b_i\) be the indicators of \(\alpha,\beta\) and put
\[
h_i=q+\sum_{j<i}(b_j-a_j),\qquad
Q_i=(h_i-1)b_i+(h_i-2)a_i,\qquad
M_i=(h_i-1)b_i-(h_i-2)a_i.
\]
The ordinary trajectory follows the unreflected height \(h_i\) while it remains in \(\{1,2\}\). An exit through \(3\) is permanent. An exit through \(0\) is safe because at that layer the trajectory from \(0\) is no higher than the original safe reference trajectory, and the remaining maps are nondecreasing. Along an unexited walk both \(Q_i\) and \(M_i\) vanish until its first exit. There \(Q_i\) is \(1\) at the top or \(-1\) at the bottom, and \(M_i=1\) in both cases. A walk with no exit is safe. At a query in state \(0\) the cut always accepts by the same monotonicity argument. At state \(3\) it always rejects.

For \(B>1\) put \(W_i=B^{s-i}\) for \(0\le i<s\). The rational function
\[
R_B=\frac{-1+\sum_i W_iQ_i}{1+\sum_i W_iM_i}
\]
approaches \(1\) for a top exit and \(-1\) otherwise, uniformly over all legal suffixes of that length. If there is no exit the value is exactly \(-1\). Otherwise divide numerator and denominator by the weight of the first exit. The two tails have absolute value at most \((s+3)/(B-1)\): each coefficient is at most \(s+3\) in absolute value and the weights shrink geometrically. The bias contributes at most \(1/B\). This proves positivity of the denominator for sufficiently large \(B\) and arbitrarily small error. The signed accepted label is approximated by \(-R_B\).

Each indicator for a letter read by a decision tree of depth at most \(r\) is an exact real polynomial of degree at most \(r\). Expand the tree as a sum of products of queried bits and their complements along accepting paths. Thus the numerator and denominator have degree at most \(2r\), regardless of \(L\). This is a degree statement. The weights need not have polynomial-length binary representations. Lean checks the finite first-exit identity and the sign of its dedicated weighted sum, with an explicit integral radix depending only on the suffix length. [Lean proof](OrderedCounterExit.lean)

## The pair of opposite saturating shifts

For \(\alpha=0012,\beta=1233\) write \(S_t=\#\beta-\#\alpha\) up to layer \(t\). Before the running range of \(S\) exceeds two, the low and high trajectories are
\[
S_t-\min_{j\le t}S_j,\qquad 3+S_t-\max_{j\le t}S_j.
\]
The update formulas continue to hold at the first time the running range reaches three: a new minimum can reflect only the lower track, and a new maximum only the upper track, with the other track still within \([0,3]\). The tracks would meet there and stay merged. The two terminal states are distinct, so the whole range is at most two. The high finish being \(3\) gives \(S_L=\max_{j\le L}S_j\).

Take \(H_t=2+S_t-S_L\). This value is in \(\{0,1,2\}\), follows the shifts exactly, starts at or above \(0\), and ends at \(2\). Hence \([q\le H_t]\) is a coherent cut. For \(q=1,2\) its values are respectively \(H_t-\binom{H_t}{2}\) and \(\binom{H_t}{2}\), so its signed bits have exact real degree at most \(2r\). For \(q=0,3\) they are constant. This is also a uniform \(\mathsf{SPP}\) representation for a uniformly constructible safe family: \(H_t=A-B\) with \(A,B\) path counts, and
\[
\binom{A-B}{2}=\binom A2+\binom{B+1}2-AB
\]
is a difference of path counts. If there is no identity step, \(D_t=S_L-S_t\in\{0,1,2\}\) has parity \(L-t\). For odd \(L-t\) it equals one. For even \(L-t>0\), \(D_{t+1}=1\), so a single letter evaluation gives \(D_t=1+(b_t-a_t)\). At \(t=L\) it is zero. [Gap functions and \(\mathsf{SPP}\)](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)

## The other pairs

All other pairs admit an indexed cut algorithm in \(\mathsf{P}^{\mathsf{NP}}\) relative to the letter evaluator. It is useful to give the cases explicitly because the theorem permits changing the alphabet.

- A rank-one letter cannot occur, since it would merge the terminally distinct tracks. If one generator has rank two, the latest occurrence in the query prefix puts the two tracks in its two-element image, in order. The remaining nonidentity word consists of powers of the other letter. Its exponent truncated at three suffices because any nondecreasing map on four states stabilizes each orbit by its third step. Without the reset use start \(0\). Suffix counts truncated at three, and the latest reset, are found using existential index queries. The downward cut at the low track then suffices. The case of just one nonidentity generator uses the same truncated-count argument.
- If both letters have rank three and a mixed pair \(\alpha\beta\) loses rank, find the last \(\alpha\) with some later \(\beta\) in the prefix, then the first \(\beta\) after that \(\alpha\). They are consecutive among nonidentity positions. Their composition has rank two: composition of two rank-three maps has rank at least two, and loses one image point here. So again both tracks are known. The remaining nonidentity word is \(\beta^b\alpha^a\); if this pair never occurs, the whole nonidentity prefix has that form. All queries to find these positions and the two truncated exponents are existential searches. Use the downward cut at the low track.
- If both mixed pairs preserve rank, index the three image points of each letter by their increasing ordinal. A mixed pair transports these ordinals unchanged. Let \(\eta_\gamma\) be the restriction of \(\gamma\) to its own three-element image, reindexed by those ordinals. A common \(b\in\{0,1\}\) with \(\eta_\gamma(b)\le b\) for both letters gives a cut. When some nonidentity letter has been applied, accept precisely the first \(b+1\) states of the latest image. Identities leave the image unchanged; a mixed step keeps each ordinal, and a same-letter step preserves the initial segment. At the initial identity prefix accept the singleton \(0\). At the first nonidentity step \(0\) maps to rank zero; the last image omits only one state and has largest point \(3\) by the high-terminal hypothesis. Thus the terminal label of \(3\) is zero.

For the exhaustion in the last case, the 12 rank-three monotone maps and their induced maps on ordinals are
\[
\begin{array}{c|rrrrrrrrrrrr}
\gamma &0012&0013&0023&0112&0113&0122&0133&0223&0233&1123&1223&1233\\
\eta_\gamma &001&002&012&011&012&012&012&012&022&012&112&122
\end{array}
\]
A pair without the common threshold \(b=0\) contains \(1223\) or \(1233\), both with image \(123\). Its partner must therefore have repeated inputs \(0,1\) to be injective on \(123\). A partner of \(1223\) must omit output \(1\) or \(2\), leaving \(0023\) and \(0013\). Both meet the criterion for \(b=1\) along with \(1223\). A partner of \(1233\) must omit output \(2\) or \(3\), leaving \(0012\) and \(0013\). These are exactly the exceptional pairs treated above. If the alphabets are implicit, a constant number of existential index queries identifies which of the 34 nonidentity monotone tables occur.

## Adaptivity and the lower bound

Fix a node of a reduction's decision tree, so its description and the next address are fixed on that transcript. Use one selected coherent cut for each entire graph, reused at every address and repeat. Fix the choices in the case analysis using the actual alphabet in a fixed order, with the first allowed reset type or threshold. Even when a label is not itself forced, the reduction must work for these answers. Replace a query to any of the nonexceptional graphs by the polynomial-depth oracle computation above. At an \(\mathsf{NP}\) query with the raw bits as oracle, let \(K\) be the sum, over all witnesses, of the indicator that the deterministic verifier accepts. It is nonnegative and has degree at most \(r\). For arbitrarily large \(\lambda\), the ratio
\[
(\lambda K-1)/(\lambda K+1)
\]
approximates the \(\pm1\) answer arbitrarily well, with positive denominator and numerator and denominator of degree at most \(r\). A direct raw-bit query is exactly linear. Together with the two exceptional cases, every node has a rational approximant of degree at most \(2\max(1,r)\) to arbitrary accuracy on the finite set of assignments reaching it.

Apply bottom-up induction. Each child has a polynomial with strict correct sign on the assignments reaching that child. Write \(P_+\) and \(P_-\) for the two child polynomials, and \(N/D\) for the rational approximation to the current answer. The polynomial
\[
(D+N)P_+ +(D-N)P_-
\]
has the correct sign for sufficiently small error. Dividing by \(D>0\), the correct coefficient differs from two by at most the error, and the absolute value of the wrong coefficient is at most the error. The correct child has positive minimum absolute value on its reached finite domain, and both children are bounded on the domain reaching the parent. Pick the approximation accuracy after fixing these polynomials. Leaves have constant sign. This proves a strict sign representation of degree at most \(2\max(1,r)T\). The argument does not need a common denominator across the exponentially many possible transcripts.

For completeness, the needed classical Minsky–Papert bound has a short symmetrization proof. Average any strict sign polynomial for the some-empty-row predicate over permutations within each row. This preserves its sign and gives a polynomial of the same degree bound in the row weights \(w_i\): the average of a monomial with \(k\) variables in a row is \(\binom{w_i}{k}/\binom{4m^2}{k}\). Substitute \(w_i=(u-(2i-1))^2\) for \(1\le i\le m\). At integer \(0\le u\le2m\), all counts are valid, and exactly the odd values of \(u\) give an empty row. The resulting univariate polynomial alternates strict sign \(2m\) times, so its degree is at least \(2m\). Each substitution at most doubles degree, proving the lower bound \(m\). Taking \(m=2^n\) makes the row and column address lengths \(n\) and \(2n+2\), while the required degree grows exponentially in \(n\). [Minsky–Papert bound and its proof in Klivans–O'Donnell–Servedio](https://www.cs.columbia.edu/~rocco/Public/stoc03-ptfdb.pdf#page=26)

## Idles can matter even with two generators

The top-absorbing pair can force a simpler oracle predicate that no deterministic polynomial algorithm can solve with an \(\mathsf{NP}\) oracle relative to the challenge bits, even when each row has at most one mark. For a row with \(j\in\{0,1\}\) marks, use
\[
\beta^j\alpha\beta\alpha^j\quad\text{forward},\qquad
\beta^j\alpha\quad\text{in reverse}.
\]
Enumerate all possible mark addresses for each power, emitting the letter only at a marked address and identity elsewhere. For \(j=0\) the forward macro writes one on \(\{0,1\}\), and the reverse macro sends the probed state \(1\) to \(0\). For \(j=1\) both macros act as identity on \(\{0,1,3\}\). The reverse macros fix the endpoints. Finish with \(\beta\beta\alpha\alpha\), sending an unsettled \(1\) to \(3\) and fixing \(0,3\). The block restores both extremes on all promised tables, including the table with no empty row. At the boundary after the forward scan the cut bit at state \(1\) is forced true if there is an empty row and false otherwise. Choose a power-of-two slot for each guard scan and constant phase fields for the fixed letters; all padding is identity. The number of address bits is the sum of the row and column address lengths plus a constant.

To separate polynomial \(\mathsf{NP}^A\)-query algorithms on this promise, maintain completions with exactly one mark in every row. If an \(\mathsf{NP}^A\) query has any accepting witness under such a completion, answer yes and fix the marks in all rows touched by that accepting path. If it has none, answer no. Each direct raw query can also be answered while fixing at most one row. After polynomially many queries only polynomially many rows were fixed. Complete all remaining rows with one mark, or leave one untouched row empty. The chosen yes paths are preserved. For a no query, any purported accepting path after the deletion would still accept after refilling the deleted row at a column untouched by that path, contradicting the negative answer at that node. There are exponentially many columns. Both completions therefore induce the same transcript and demand opposite answers. To get a single separating oracle, diagonalize on disjoint blocks of rapidly increasing address lengths, fixing all other lengths visible to that run before moving to the next machine. This shows why an unrestricted relativizing \(\mathsf{P}^{\mathsf{NP}}\) bound cannot replace the oracle analysis. The no-identity case is different. [Rank reduction and the exact no-identity result](ordered-dense-rank.md)

There is a counting upper bound for this exceptional pair. After deleting identities, the mixed pairs preserve rank three, while a same-letter pair has rank two and resets distinct endpoint trajectories to its image. On any interval, let \(S_i\) be the signed prefix counts. Alternation after deletion of identity is equivalent to at least one of
\[
\sum_i S_i(S_i-1)=0,\qquad \sum_i S_i(S_i+1)=0.
\]
The summands are nonnegative on integers. Prefix sums contained in either \(\{0,1\}\) or \(\{-1,0\}\) force all nonzero steps to alternate, and either alternating orientation satisfies one equality. Test the product of the two sums for zero. It is a GapP function (the sums run over binary-addressed prefixes), so the test is in \(\mathsf C_{=}\mathsf P\). This alternation test is also in \(\Pi_2^{\mathsf P}\) by guessing the endpoints of a repeat and universally checking the intervening positions. In a query prefix binary search for the latest starting index of a nonalternating suffix; this locates the left letter of the last repeat. Its right letter is the next nonidentity. After the repeat the ordinals are transported without change. If there is no repeat, the low ordinal is zero in the latest image (or the state is still the original start on an identity-only prefix). Thus the downward cut is evaluable in \(\mathsf P^{\mathsf C_{=}\mathsf P}\), and more precisely in \(\mathsf P^{\mathsf C_{=}\mathsf P\cap\Pi_2^{\mathsf P}}\). Existential index queries can be answered by complementing a zero-path-count test, which is in the intersection.

## Why the high-terminal promise matters

For a graph supplied separately for each input, two letters can already force the unrestricted some-empty-row predicate if the trajectory from \(3\) need not end at \(3\). Use \(a=0002\), \(b=1233\), and store the forward answer on the pair \((0,2)\). For a row with \(j\) marked entries, in chronological order use
\[
 b(ba)^j bba \quad\text{in the forward pass},\qquad (bab)^j a \quad\text{in the suffix}.
\]
The forward macro is identity on \(\{0,2\}\) if \(j>0\), and sends both states to \(2\) if \(j=0\). To see this, \(b\) sends the pair to \((1,3)\), \(ba\) returns it to \((0,2)\) and fixes that pair, and \(bba\) is identity on \((0,2)\) and maps \((1,3)\) to \((2,2)\). The suffix macro is identity on \(\{0,2\}\) if \(j>0\), and sends both to \(0\) if \(j=0\). Here \(bab\) sends the pair to \((1,3)\), fixes that image, and \(a\) sends it back.

Start in \(0\), scan the forward macros, query \(2\), scan the suffix macros, and apply a final \(b\). The actual trajectory ends at \(1\) in either case. With an empty row the actual trajectory reaches the probe. Without one the probe persists at \(2\) through the suffix scan and the final \(b\) takes it to \(3\). Thus this is a safe, forced \(\Sigma_2^{\mathsf P}\) readout for individual graphs, because the local tests read one bit of the quantified predicate at a time. Pad each guarded word to four slots per column and each row scan to a power of two; complementing index fields is unnecessary because the guards are all testing the same label. Two equal-sized half-blocks with a spare phase for the final \(b\) suffice.

In a positive block, the first forward row puts the entire chain in \(\{0,2\}\) (its final letter is \(a\)), and any empty row ultimately sends the whole chain to one common state after the suffix. Such a block erases earlier rejecting continuations if appended after them. The block therefore does not give the stable one-graph-per-length construction by simple concatenation. [Finite writer and probe identities](OrderedUnanchoredReplay.lean)

## Scope

Succinct word evaluation is the setting of balanced leaf languages. Results for levels of dot-depth give classes for the entire level. The additional facts here concern freedom to choose a coherent cut and the fact that even an adaptive reduction can be answered by particular valid cuts of low rational degree. The oracle obstruction leaves open an unrelativized completeness proof exploiting the structure of a succinct verifier. Likewise the short-advice model in the preceding rank bounds has its own quantifiers: the reduction here receives a label, with no arbitrary extra advice or descriptions of complete cut circuits. [Borchert–Lozano](https://eccc.weizmann.ac.il/eccc-reports/1996/TR96-006/) · [Borchert–Lange–Stephan–Tesson–Thérien](https://doi.org/10.1142/S0129054105003200)
