# Rank bounds for succinct ordered transitions

Fix \(m\ge 1\) and write \(Q_m=\{0,\ldots,m-1\}\) with its numerical order. A word of length \(L\) gives a total nondecreasing map \(f_i:Q_m\to Q_m\) at each position \(0\le i<L\). The input gives \(L\) in binary and a circuit that evaluates a letter on its binary index. One can instead use a circuit for \(f_i(q)\) on the index and the state \(q\), since \(m\) is fixed. Words on subintervals have the same representation. Write
\[
 F_{a,b}= f_{b-1}\circ\cdots\circ f_a,\qquad F_{a,a}=\mathrm{id},
 \qquad \operatorname{rank}(F)=|F(Q_m)|.
\]
Here \(\Delta_j^P=P^{\Sigma_{j-1}^P}\), with \(\Delta_1^P=P\).

For a fixed \(r\) with \(1\le r\le m\), trajectory evaluation on words promised to have product rank at least \(r\) is in \(\Delta_{m-r+1}^P\). For \(1\le r<m\), testing whether \(|F_{0,L}(S)|\le r\) for a specified source set \(S\subseteq Q_m\) is in \(\Sigma_{m-r}^P\). These statements hold relative to every oracle \(A\), with letters evaluable in \(P^A\) and the output classes relativized to \(A\). The unpromised trajectory bound is the case \(r=1\). The companion constructions give matching completeness for trajectory decisions and full-chain rank tests whenever the stated upper class is above \(P\).

## Removing one state

A nondecreasing bijection of a finite chain is the identity. Hence every nonidentity letter \(f\) has rank at most \(m-1\). For \(m\ge 2\), choose a canonical \((m-1)\)-element set \(E_f\) containing its image, for example by omitting the least state absent from the image. Let \(e_f:Q_{m-1}\to E_f\) be the increasing bijection.

Let \(i_1<\cdots<i_b\) be the nonidentity positions of the input word. If there are none, its product is the identity. Otherwise form a new word on \(Q_{m-1}\), using the same clock positions. It has the identity at the old identity positions and at \(i_1\), and has the letter
\[
       g_{i_j}=e_{f_{i_j}}^{-1}\circ f_{i_j}\circ e_{f_{i_{j-1}}}
       \qquad (2\le j\le b).
\]
The inverse is applied only in \(E_{f_{i_j}}\). Each \(g_{i_j}\) is total and nondecreasing. Denote the new product by \(G\). After applying \(f_{i_1}\), encode its output with \(e_{f_{i_1}}^{-1}\). At each further nonidentity position, decoding the result of the new letter gives exactly the result of the old letter on the previously decoded state. The identities leave both states unchanged. Thus
\[
       F_{0,L}=e_{f_{i_b}}\circ G\circ
                     e_{f_{i_1}}^{-1}\circ f_{i_1}.
\]
For trajectory evaluation this gives the initial encoded state and the final decoding. For the image of a specified source set \(S\), use the encoded source set \(S'=e_{f_{i_1}}^{-1}(f_{i_1}(S))\), so \(|F_{0,L}(S)|=|G(S')|\). Also \(\operatorname{rank}(G)\ge\operatorname{rank}(F_{0,L})\), since the decoded image of \(G\) contains the image obtained from the encoded first-letter outputs. In particular the promised rank bound survives the removal of one state.

Let \(B\) be an \(\mathrm{NP}^A\)-complete oracle. An interval of clock positions contains a nonidentity letter iff a binary position witnessing this fact exists. The verifier evaluates a letter in \(P^A\). Consequently the first and last nonidentity, or the nearest nonidentity strictly before a specified position, can be found in \(P^B\) by binary search with interval queries. This uses a number of oracle queries linear in the bit length of an index. Thus the new transition evaluator and initial and final encoding data are in \(P^B\). The exponentially many positions remain implicit. In particular the new evaluator can call its oracle on individual positions as needed by the inductive algorithm.

## Oracle levels

If \(m=r\) in the trajectory problem, the word has full rank, so every letter is the identity and the answer is immediate. For \(m>r\), apply the preceding construction and the trajectory bound for \((m-1,r)\) relative to \(B\). It uses \(\Delta_{m-r}^{P,B}\), which is contained in \(\Delta_{m-r+1}^{P,A}\) by the oracle definition of the hierarchy. The deterministic \(P^B\) steps before and after the recursive call fit into the same bound. This includes \(m=r+1\), where the reduced trajectory problem is polynomial time relative to \(B\).

For the restricted-source rank test, the base is \(m=r+1\). If \(|S|\le r\) the test succeeds. Otherwise \(S\) is the full chain. Its image falls below full rank exactly when some nonidentity letter occurs, an \(\mathrm{NP}^A\) test. For \(m>r+1\) the reduction above sends the test to the \((m-1,r)\) restricted-source rank test with the encoded set \(S'\). It uses \(\Sigma_{m-r-1}^{P,B}\), a subclass of \(\Sigma_{m-r}^{P,A}\). The \(P^B\) preprocessing fits inside the relative class before lowering the oracle, since \(m-r-1\ge 1\). When the entire word is the identity, test \(|S|\le r\) directly. This proves the rank bound without a promise on intermediate image sizes.

The relation to the full-chain lower bounds is particularly simple. Padding an ordered chain by isolated fixed states increases the rank by exactly the number of those states. A rank-one test on \(m-r+1\) states becomes the rank-at-most-\(r\) test on \(m\) states by adding \(r-1\) such states. For the trajectory promise, embed the corresponding \((m-r+1)\)-state trajectory instance in the upper interval and fix the \(r-1\) lower states. The product then has rank at least \(r\) regardless of the word on the upper interval. The rank-one and trajectory lower constructions in the companion note therefore give the matching respective hierarchy levels.

## Safe cuts with several terminal images

Let \(A_{\mathrm{start}}\) be the allowed starting states and \(B_{\mathrm{end}}\) the forbidden terminal states. The graph is safe when
\[
       R=F_{0,L}(A_{\mathrm{start}})\subseteq Q_m\setminus B_{\mathrm{end}}.
\]
A cut gives a Boolean label \(c(t,q)\) to each state at each layer, accepts the starts, rejects the forbidden terminal states, and propagates acceptance along every edge. Assume the graph is safe and \(|R|\ge r\) for a fixed \(1\le r<m\). Every suffix image contains \(R\). This gives a uniform label algorithm in \(\Sigma_{m-r}^P\), and a label algorithm in \(\Delta_{m-r}^P\) with \(O(\log(L+2))\) bits of advice per graph.

For the uniform algorithm choose the complement of backward reachability to \(B_{\mathrm{end}}\),
\[
       c(t,q)=[F_{t,L}(q)\notin B_{\mathrm{end}}].
\]
Safety ensures that starts are accepted. Each edge gives the equality \(F_{t,L}(q)=F_{t+1,L}(f_t(q))\), so the labels propagate. The empty suffix gives terminal rejection. If \(\operatorname{rank}(F_{t,L})\le r\), its image equals \(R\) and contains no forbidden state. Therefore the zero-label predicate is
\[
       \operatorname{rank}(F_{t,L})\ge r+1
       \;\land\; [\text{the rank-promised trajectory evaluator returns a state in }
                   B_{\mathrm{end}}].
\]
The evaluator is extended arbitrarily outside its promise by running the same bounded algorithm and using any fixed answer in undefined cases. The rank conjunct restricts its use to valid inputs. The first conjunct is in \(\Pi_{m-r}^P\) and the second is in \(\Delta_{m-r}^P\) by the two preceding bounds at threshold \(r+1\). Their conjunction is in \(\Pi_{m-r}^P\). Complementing gives the claimed class for the accepted label. The algorithm needs the safety and terminal-image hypotheses only as promises about its outputs.

For the advice algorithm, give the latest \(a\) with \(\operatorname{rank}(F_{a,L})\le r\), or a flag that no such position exists. The empty suffix has rank \(m>r\), so every such \(a\) is a transition position. If there is no such position, the whole product has rank at least \(r+1\). Every prefix then has rank at least \(r+1\) as well. Use ordinary forward reachability from \(A_{\mathrm{start}}\), evaluating a constant number of trajectories from the designated states at level \(\Delta_{m-r}^P\).

If \(a\) exists, set all labels through layer \(a\) to true. At layer \(a+1\) start from \(f_a(Q_m)\), and use ordinary forward reachability from that set at all later layers. Every edge leaving layer \(a\) lands in this set. The later cut propagates along edges, and its terminal reachable set is \(F_{a,L}(Q_m)=R\), which is safe. By maximality of \(a\), the word on \([a+1,L)\) has rank at least \(r+1\). All its prefixes therefore satisfy the same rank promise, and can be evaluated at level \(\Delta_{m-r}^P\). The advice is independent of the read address. For a fixed graph family it is one short value per graph of the family. A uniform choice of this value takes \(\Delta_{m-r+1}^P\) time, by binary search with the rank test, since suffix rank is nondecreasing in its starting position.

The finite suffix statements are checked in Lean. They establish the containment of terminal images in suffix images, the rank requirement for reaching a forbidden state, the cut at a suffix of rank at most \(r\), and the rank monotonicity used to select and evaluate that cut. The polynomial-hierarchy bounds use the oracle recursion proved above. [Finite suffix lemmas](OrderedSuffixRankCut.lean)

The classes here concern evaluation of cut labels. An ordinary Boolean circuit produced by substituting oracle gates requires separate bounds on oracle circuit complexity. Likewise, if the graph description is allowed to depend on each input rather than just its size, the short advice for one graph need not supply a common value for all those inputs. The single-instance and fixed-family lower constructions distinguish these settings. Additional accepted terminal images in either construction can be supplied by fixed isolated allowed states, with the original lower-bound graph on the remaining contiguous interval.

In the case \(r=m-1\), the advice bound gives an ordinary cut of \(O(\log(L+2))\) gates. If every letter is the identity, keep the starting set as a constant mask on states. Otherwise the advised position \(a\) is the last nonidentity letter, all subsequent letters are identities, and the cut uses the fixed mask \(f_a(Q_m)\) after \(a\). A binary comparison with \(a\) selects the two cases. The two-state linear bound is the case \(m=2\) and \(r=1\).

## Relation to succinct word problems

The standard leaf-language framework identifies the succinct circuit version of any fixed language as complete for its leaf-language class. The aperiodic case gives a polynomial-hierarchy bound through star-free languages. The correspondence between classes of languages at the delta levels of dot-depth and the polynomial hierarchy is also known. The argument here supplies bounds directly in terms of the state count and image rank of one ordered transformation model. It also yields the separate bounds on safe cuts, with and without advice. [Borchert and Lozano, succinct circuit representations and leaf languages](https://doi.org/10.1016/0020-0190(96)00096-8) · [Vollmer, Sections 3.1–3.2](https://arxiv.org/pdf/cs/9809115) · [Borchert, Lange, Stephan, Tesson and Thérien, delta-level correspondence](https://doi.org/10.1142/S0129054105003200)
