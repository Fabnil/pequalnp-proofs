# Forced probes when a product keeps rank two

Use the chain \(0,\ldots,N\), the two full saturated unit shifts, and a binary length \(T\) with a circuit for the letter at each index. A cut contains the allowed starts, is closed under each forward edge and omits the final state \(N\). We ask for a designated probe \((t,a)\) whose label agrees in all cuts. A polynomial-time reduction may construct a graph for each input. In the lower bounds below, \(N,T\), the singleton start and the probe can all be fixed for an input length, with only the word decoder varying with the input.

- On exactly four states and with full product rank exactly two, the total languages realizable by forced probes are exactly \(\mathsf{NP}\cap\mathsf{coNP}\).
- With binary width the corresponding class is \(\mathsf{NP}^{\mathsf{PP}}\cap\mathsf{coNP}^{\mathsf{PP}}\). The upper bound uses full rank at least two and the lower bound has full rank exactly two.
- For a fixed probe of some-empty-row on \(m\) independent \(B\)-bit rows, one read per letter and full rank at least two on every table require \(t+1\ge B^{m-2}\), for \(B\ge2\) and \(m\ge3\). This is independent of the permitted width. A rank-two construction attains the resulting \(\Theta(m\log B)\) clock bit length and full product defect \(2\max(m,B)\).

## Certificates from opposite sides of the probe

Write \(P_i\) for the signed prefix height. Let \(M_-\) and \(m_-\) be its maximum and minimum up to \(t\), \(M_+\) its maximum from \(t\) to \(T\), and \(m_*,M_*\) its full extrema. Put \(z=P_T\), \(q=a-P_t\), and use one start \(s\). Subtracting \(P_i\) from the state at layer \(i\) gives consecutive clips to \([-P_i,N-P_i]\). Since full rank is at least two, \(M_*-m_*<N\). The entire word and both pieces clip to their intersected intervals in these coordinates. For example the shifted actual state at the probe is \(\operatorname{clip}_{[-m_-,N-M_-]}(s)\). [Interval geometry](OrderedShiftEnvelope.lean)

A vertex is forced to one if it is reached by the start. It is forced to zero if it reaches the forbidden top. If neither applies, the forward reachable set and the backward safe set give opposite labels, so it is unforced. For the suffix the zero condition is
\[
q\ge N-z \quad\text{and}\quad M_+=z .
\tag{1}
\]
Thus a certificate for label one on forced probes may exhibit \(q<N-z\), or a later height greater than \(z\).

The alternative certificate for label zero is
\[
q\ge N-z \quad\text{and}\quad \bigl(s<q\ \text{or}\ M_->z\bigr).
\tag{2}
\]
If (1) holds and \(s\ge q\), a full maximum equal to \(z\) would send the actual start to \(N\). Safety gives a peak above \(z\) before the probe. Conversely if (2) holds, the lower prefix clipping bound is strictly below \(q\), because
\[
-m_-\le -m_*<N-M_*\le N-z\le q .
\]
If the start is below \(q\), clipping cannot bring it that high. If an earlier height exceeds \(z\), the upper prefix clipping bound is strictly below \(q\). In both cases the probe is unreachable. Its forcing promise now supplies (1). The converse is the part that would fail if the full product merged all states. [Lean certificate](OrderedRankTwoProbeCertificates.lean)

On binary-indexed words, comparing any two heights plus a supplied binary offset is a \(\mathsf{PP}\) test. Each height is a gap of letter counts. A proposed peak index has polynomial length and the comparison uses a constant number of signed count tests. This gives an \(\mathsf{NP}^{\mathsf{PP}}\) certificate for each answer. With full defect bounded by a polynomial \(D<N\), both signs are even nonzero tests of GapP functions. All heights and differences lie in \([-D,D]\). Use a product of squared roots for the complement of each inequality in this band. For (2), multiply the penalty for the common clearance by the sum of the penalties for the start comparison and all earlier peaks. This is nonzero exactly on the zero labels. The [backward zero test](ordered-shift-defect-barrier.md) gives the other sign. For total reductions at polynomial defect this puts the language in \(\mathsf C_{=}\mathsf P\cap\mathsf{coC}_{=}\mathsf P\). [GapP closure](https://www.cse.sc.edu/~fenner/papers/gaps.pdf)

## Four states and dual verifiers

With \(N=3\) and full rank exactly two the range of \(P_i\) is exactly two. An adjacent \(UU\) or \(DD\) must occur, since an alternating word stays in a span of one. Normalize the signed heights to \(\{0,1,2\}\). A pair of equal letters starts at an even normalized height. The pair's index determines the parity of the normalized heights at every layer because steps are of size one. A normalized height of odd parity is one. An even height is zero before \(U\) and two before \(D\). At the final layer read the preceding height and apply the last letter. Subtracting the normalized height at layer zero gives the original \(P_i\). A certificate for either sign can supply one address of a verified equal pair and use (1)–(2) with locally computed heights. All valid equal pairs give the same normalization parity. This proves the upper bound in \(\mathsf{NP}\cap\mathsf{coNP}\). [Lean parity arithmetic](OrderedRankTwoProbeCertificates.lean)

Conversely, use polynomial-time verifiers for membership and nonmembership in a language in \(\mathsf{NP}\cap\mathsf{coNP}\). Scan the nonmembership witnesses before the probe and the membership witnesses after it. A qualifying witness contributes \(UUDD\) and every other witness contributes \(UDUD\). Every block returns to signed height zero. Exactly one scan reaches height two. Append one final \(U\), start at state 2, probe state 2 at the boundary of the scans and forbid state 3. If the earlier scan reaches height two, it clips the start down to state 1 at the probe layer. The probe still reaches 3, while the start finishes at 2. If the later scan reaches height two, the start reaches the probe and the later clip sends it to 2. The full span is always two and hence the full rank is two. [Lean safety and forced label](OrderedRankTwoProbeCertificates.lean)

The clock uses a phase bit, a padded witness field and two bits for the position in its block, with a final-letter case. The decoder can be in \(\mathsf{AC}^0\) by extending the guessed witness with the Boolean gate trace of the original verifier and checking all gate equations in parallel. The same construction works under a promise of dual witnesses. For example, given a pinned 3-CNF promised to have at least one extension and to agree on a designated bit in every extension, the two scans test extensions with that bit zero and one. This constructs a forced rank-two probe for the bit without a selector for the extension. A separate such graph for each witness bit applies in particular to total unique-extension families.

## Binary width and majority witnesses

For any language in \(\mathsf{NP}^{\mathsf{PP}}\), membership has the form \(\exists y\ V(x,y)\), with \(V\) in \(\mathsf{PP}\). Guess a transcript of the nondeterministic choices and of the PP queries, then reconstruct the queries and check all answers in parallel. The consistency predicate is in PP by complement and polynomial truth-table closure. Apply this to both \(L\) and its complement. [Fortnow and Reingold](https://lance.fortnow.com/papers/files/pptt.pdf)

A verifier \(V\in\mathsf{PP}\) is a strict-majority test over \(M=2^k\) binary guesses with \(k\ge1\). Use excursions indexed by \(y\) and by a proposed accepting count \(c>M/2\). Let \(g=\#V(x,y)-c\), where \(\#V(x,y)\) counts the accepting guesses in the majority verifier. Express \(g=\sum_{i<2M}d_i\), with \(d_i\) the \(M\) acceptance indicators followed by \(M\) terms equal to \(-1\) for \(i-M<c\) and zero otherwise. Put \(K=(2M)^2\) and \(H=4K+2\). Begin an excursion with \(2K\) up steps. For each of the \(K\) ordered pairs of indices emit a pair of letters with net signed sum \(-2d_i d_j\), using \(UD\) for zero. This scan stays in \([0,4K]\) and ends at \(2K-2g^2\). Take \(H-2K\) up steps, so its last height is \(H-2g^2\), and mirror the full excursion to return to zero. It stays in \([0,H]\) and reaches \(H\) exactly when \(\#V(x,y)=c\).

Use the excursions for the nonmembership verifier before the probe and those for the membership verifier after it. The two verifiers can be padded to common witness lengths. End the word with \(H-1\) up steps and set \(N=H+1\), start 2 and probe 2 at the scan boundary. The same two-peak calculation applies with 2 replaced by \(H\) as the maximum height. Exactly one side attains \(H\), the actual start finishes at \(N-1\), and the full rank is exactly two. The decoder uses comparisons, binary arithmetic and two local evaluations of the deterministic counted predicate. The width, word length and address fields have bit lengths polynomial in the source input length. The proof encodes both decision certificates in the graph for the given input. A single graph per length with input-dependent probe addresses would need a separate construction. [Earlier shared rank-two equality probes](ordered-rank-two-single-start.md)

## A sharp clock bound for one raw read per letter

Let the word take \(mB\) independent raw bits, arranged as \(m\) rows of length \(B\). The length, width, starts and probe are fixed independently of those bits. Each fixed letter address is allowed one raw read, so every signed height and its differences are affine in the raw table, with even integer coefficients at nonconstant coordinates. Suppose every table gives a safe rank-at-least-two graph, and every cut labels the probe one exactly when some row is empty. The certificate (2) applies with the largest start if the fixed nonempty start set has more than one member. Its sufficiency shows that every start lies below the probe. Its necessity uses safety of the largest start.

Define the common affine predicate
\[
 A(X)=a+P_T(X)-P_t(X)-N\ge0 .
\]
All tables without an empty row satisfy it. The remaining clause of (2) is a disjunction of strict affine inequalities
\[
 a-s-P_t(X)>0
 \quad\text{or}\quad
 P_i(X)-P_T(X)>0\quad (0\le i<t).
\tag{3}
\]
We omit \(i=t\) because \(A\ge0\) and \(a\le N\). Each of these \(t+1\) tests gives a sound certificate for having no empty row when combined with \(A\ge0\). They jointly cover every such table.

Write \(A=c+\sum_i A_i(X_i)\), with \(A_i\) the linear expression of row \(i\). Let \(\mu_i\) be its minimum on nonempty rows. Independent minimization gives \(c+\sum_i\mu_i\ge0\). If some \(\mu_i>0\), fix a row \(k\) of largest \(\mu_k\) to have two marks at distinct positions. Each coefficient in that row is at least \(\mu_k\), by testing singleton rows, so this reserves slack at least \(\mu_k\) over its minimum. If all \(\mu_i\le0\), keep every row free. In either case, every table with exactly one empty free row and the other rows nonempty still satisfies \(A\ge0\). The new empty row loses at most the reserved slack. There are at least \(m-1\) free rows.

Consider the \(B^h\) tables with one mark per free row, where \(h\) is the number of free rows. Any single affine certificate in (3) can cover only tables whose mark choices differ pairwise in at most one row. Otherwise take two covered tables \(X,Y\) with distinct marks in two free rows \(u,v\). Reallocate the two marks of row \(u\) to one table and the two marks of row \(v\) to the other. Retain their rows elsewhere. The resulting tables \(Z,W\) each have one empty row and satisfy \(X+Y=Z+W\) entrywise. Both satisfy \(A\ge0\). By affinity the sum of their scores in the chosen strict test equals the positive sum for \(X,Y\), so at least one passes. This contradicts soundness. A set of mark choices of Hamming diameter one has at most \(B\) elements because any distinct pair fixes the unique coordinate in which a third vector can differ from either. Hence
\[
             t+1\ge B^{h-1}\ge B^{m-2}.
\]
The lower bound is already on the prefix, even if the rest of the word is far longer. For \(m=2^n\) and \(B=4m^2\), the address must have \(\Omega(n2^n)\) bits. The proof also allows deterministic raw preprocessing that fixes the graph parameters and makes \(k\) direct reads. Fix its transcript on a no-empty table and freeze every touched row. The same argument applies to the at least \(m-k\) untouched rows, on all completions of that transcript. [Lean affine crossing and cover count](OrderedAffineClockCover.lean)

The argument also gives a defect bound \(D\ge m-1\). Choose a covered singleton table among the free rows. Removing its mark from any free row preserves \(A\ge0\), so the chosen affine test must become nonpositive. Each marked variable in the free rows therefore has a positive even coefficient in that test. Its range on the full cube has length at least \(2(m-1)\). Each test in (3), after its constant offset, is one signed prefix difference. A uniform full defect cap and full rank at least two confine that difference to \([-D,D]\). The [earlier one-read bound](ordered-shift-defect-barrier.md) also gives \(D\ge2B-1\).

For a matching clock upper bound take \(H=2\max(m,B)\) and \(N=H+1\). Before the probe enumerate every tuple of one column per row. For a tuple start with \(H-2m\) up steps and use \(UU\) for each selected marked cell, \(UD\) otherwise. Reverse and negate to restore height zero. This excursion attains \(H\) exactly if every selected cell is marked. After the probe enumerate the rows. Start each excursion with \(H-2B\) up steps and use \(UU\) for each zero bit, \(UD\) otherwise, then reverse and negate. This excursion attains \(H\) exactly on an empty row. The neutral pairs can rise by one, so even one failed test keeps the maximum below \(H\). All heights are in \([0,H]\). Exactly one scan contains a peak at \(H\). Append \(H-1\) up steps and use start and probe state 2. The same separated peaks ensure safety, forcing and full rank exactly two on every table. The horizon is \(2H(B^m+m)+H-1\). A tuple address and a row position specify the one cell to read. For \(B\) a power of two the tuple consists of fixed-width column fields. For general \(B\) binary division recovers the digits. The decoder is polynomial in the binary clock length. Increasing \(N\) and starting and probing at \(N-H+1\) gives the same defect and a larger full rank.

The [short-clock construction with rank one allowed](ordered-shift-defect-barrier.md) achieves \(O(mB)\) letters with the same one-read interface. Its start and forbidden-passing paths merge precisely in the empty-row case. This explains the distinction made by the full-rank promise. The clock result is a limitation of fixed forced probes with the stated access model, and leaves reductions that can read several raw cells per transition open.

Lean checks the prefix certificate, separated peaks, normalized parity, preservation of affine sums under crossings and the finite covering inequality. The reductions to the two complexity classes, the signed word schedules and the binary address bounds are proofs in the text. [Certificate audit](OrderedRankTwoProbeCertificates.audit.log) · [Clock audit](OrderedAffineClockCover.audit.log)
