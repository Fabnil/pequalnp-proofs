# Witness-search bounds from rank-loss advice

Let \(X\) be an \(m\times B\) Boolean table, with the promise that every row is nonempty. A shared layered graph on \(\{0,\ldots,N\}\) is obtained from \(X\) by evaluating an ordered word \(f_1,\ldots,f_T\). Every letter is nondecreasing and \(1\)-Lipschitz. The public parameters, start set and forbidden terminal set are independent of \(X\). On promised tables the graph is safe and the full product has rank defect at most \(H\), where \(N\ge2H\). At any fixed time and state, evaluation of the letter uses at most \(d\) raw cell queries. The decoder can repeat rows, interleave them, or choose cells adaptively.

An extraction algorithm can ask for the label at any layer and state of one coherent cut. It can also read raw cells. It has no other information about \(X\), and must solve witness search for every valid cut. If it outputs a witness in every row using at most \(P\) cut probes and \(Q\) raw reads, set
\[
 D=2HdP+Q+m .
\]
For a singleton start, extraction with success probability at least \(\eta>0\) on every promised table and every valid cut requires
\[
 \eta B^m
 \ \le\
 2^H\binom{T+H}{H}\left(\frac{\mathrm e D}{m}\right)^{2m}.
 \tag{1}
\]
For any public start set, the factor \(2^H\binom{T+H}{H}\) can be replaced by \(3^H\sum_{\ell=0}^{\min(H,N)}\binom{N}{\ell}T^\ell\). No condition is imposed on the product or safety outside the promise.

This applies to a decoder that evaluates a requested state image with \(d\) reads, even if no \(d\)-read tree chooses the whole letter. In fact the proof only uses degree at most \(d\) for the displacement of each letter at one public state in \([H,N-H]\). The adversarial cut is the forward reachable set. The argument uses its labels at arbitrary addresses, including addresses selected by earlier answers.

For a singleton start \(s\in[3H,N-3H]\) there is also a bound without a horizon term. A deterministic extractor that always succeeds must have
\[
 2H(H+2)dP+Q\ge m(B-1).
 \tag{2}
\]
The two bounds use different information about the decoder. The advice argument in (1) needs only the public anchor's displacements; (2) evaluates the letter at a candidate state as well.

## Describing the reachable cut

Write \(F_i=f_i\circ\cdots\circ f_1\), with \(F_0\) the identity. Its image is an integer interval, its slope on each neighboring pair is zero or one, and its defect is
\[
 F_i(0)+N-F_i(N)\le H .
\]
Consequently its displacement is between \(-H\) and \(H\) everywhere, and its image contains the public anchor \(z=H\). Put \(b_i=f_i(z)-z\) and \(P_t=\sum_{i\le t}b_i\). For a fixed table let \(r_i\) be the rank lost between \(F_{i-1}\) and \(F_i\). On the image of \(F_{i-1}\), the nonincreasing displacement \(f_i(u)-u\) has variation exactly \(r_i\). In particular, for a trajectory starting at \(s\),
\[
 F_t(s)=s+P_t+\sum_{i\le t}\delta_i(s),\qquad
 \delta_i(s)=F_i(s)-F_{i-1}(s)-b_i,\qquad
 |\delta_i(s)|\le r_i.
\]
The sum of the \(r_i\) is at most \(H\). The bound \(|P_t|\le H\) follows by telescoping the endpoint displacements. At every letter, \(b_i\) lies between the displacements of the upper and lower endpoints of the previous prefix image. Summing gives \(F_t(N)-N\le P_t\le F_t(0)\).

For a singleton start \(s\), record the nonzero \(\delta_i(s)\) and their times as advice \(a\). A list with \(j\) entries has \(\binom Tj\) choices of times, \(2^j\) choices of signs and \(\binom Hj\) choices of positive magnitudes with sum at most \(H\). There are at most \(2^H\binom{T+H}{H}\) choices in total. For each fixed advice \(a\) and probe \((t,v)\), define a label by equality of \(v\) with the guessed \(s+P_t+\sum_{i\le t}\delta_i(s)\). One advice per table gives the actual reachable cut. For all advice, even an incompatible choice, the label is a Boolean function of the integer \(P_t\) on its \(2H+1\) possible values. This function has a real interpolation polynomial of degree at most \(4H\). The raw degree of \(P_t\) is at most \(d\), by expanding each finite reader tree. Therefore the label has a real extension of degree at most \(2Hd\), Boolean on every promised table. The extension may take other values off the promise.

For arbitrary starts also record, for each original adjacent pair that becomes flat under \(F_T\), its first collapse time. Once collapsed, a pair stays collapsed. The advice therefore determines \(r_i\) and all the flat pairs of every \(F_i\). Record the \(\delta_i(0)\) only at the times with \(r_i>0\); the number of choices of these integers is at most \(\prod_i(2r_i+1)\le3^H\). For each layer, \(F_t(u)\) is its guessed bottom value plus \(u\) minus the number of recorded flat pairs below \(u\) with first collapse time at most \(t\). Membership of \(v\) in the image of the public start set under this guessed map is again a fixed Boolean function of \(P_t\). This proof only needs existence of that interpolation polynomial. It does not charge for computing its interpolation values.

## Verifying the output makes the polynomial vanish off the promise

Fix advice \(a\) and the extractor's random coins. Represent the extractor as a decision tree. Each probe address is fixed at its node, regardless of how earlier addresses were chosen. Replace a cut answer by its degree-\(2Hd\) extension and a raw answer by its corresponding raw variable. For a zero answer use one minus the polynomial. Multiply the answer polynomials along the path to each leaf \(\ell\). If that leaf outputs columns \(w_i(\ell)\), multiply its term by \(\prod_{i=1}^m X_{i,w_i(\ell)}\). An abort or malformed output contributes zero. Sum the resulting terms into \(G_a(X)\). Algorithms with a declared bound on valid cuts can be capped at that bound on all branches of this simulation.

The resulting degree is at most \(D\). On promised tables, any fixed advice supplies Boolean answers, and exactly one leaf is taken. So \(G_a(X)\) is Boolean there, whether or not the guessed cut is valid. It is identically zero on any table with an empty row, even if the answer polynomials cease to be Boolean there. Averaging over the algorithm's coins preserves degree and gives \(0\le G_a\le1\) on the entire Boolean cube. For every promised table, the actual advice gives a valid cut, so \(\sum_a G_a(X)\ge\eta\).

Lean checks polynomial evaluation on the selected Boolean branch, vanishing on a table with an empty row for arbitrary query polynomials, and the total-degree bound in terms of the largest weighted cost of a query path. The rank-loss advice, counting and compact-table reductions are proved in text. [Lean](VerifiedQueryPolynomial.lean) · [Axiom audit](verified-query-polynomial-audit.log)

For independent Bernoulli-\(u\) cells, \(p_a(u)=\mathbb E G_a(X)\) has degree at most \(D\) and lies in \([0,1]\) on \([0,1]\). Since \(G_a\) vanishes on tables with an empty row, the coefficient of \(u^m\) in \(p_a\) is the sum of \(G_a\) over the \(B^m\) tables with exactly one mark in each row. The [singleton-table Markov bound](rank-defect-horizon.md#accepted-singleton-tables-and-real-degree) bounds this coefficient by
\[
 \frac{4^m}{(2m)!}\prod_{j=0}^{m-1}(D^2-j^2)\le(\mathrm e D/m)^{2m}.
\]
Summing over advice proves (1). For example, for a requested-row algorithm using \(p\) cut probes and \(q\) raw reads, run it separately for all \(m\) rows using the same cut and independent coins. If its per-row success guarantee is \(\rho\), one can use \(D=m(2Hdp+q+1)\) and \(\eta=\rho^m\) in (1). In particular
\[
 m\log\!\left(\frac{\rho B}{(\mathrm e(2Hdp+q+1))^2}\right)
 \le\log\left(2^H\binom{T+H}{H}\right)
\]
for a singleton start. If \(m\) and \(B\) are exponential in a size parameter while \(H,d,p,q,\log(T+1),\log(N+1)\) are polynomial and \(\rho\) is constant, the inequality fails. The same argument applies to arbitrary starts using their displayed advice bound.

There is a direct-product interpretation on independent uniform singleton rows. Write \(K\) for the applicable advice bound and \(\beta=(\mathrm e(2Hdp+q+1))^2/B\). For any fixed \(r\) requested rows, fix the other rows to nonempty values. Applying the coefficient bound to just those \(r\) rows gives probability at most \(K\beta^r\) that all requested columns are recovered using the canonical cut. Under the independent singleton distribution and per-row random tapes, let \(Z\) count the rows recovered correctly. A uniformly chosen \(r\)-subset of rows is completely correct with conditional probability \(\binom{Z}{r}/\binom{m}{r}\). This is at least \((\max(Z-r+1,0)/m)^r\), so
\[
 \mathbb E[Z]/m\le (r-1)/m+\beta K^{1/r}.
\]
With \(r\le\alpha m/2\) the same calculation gives \(\Pr[Z\ge\alpha m]\le K(2\beta/\alpha)^r\). These statements allow the algorithm to consult the same cut at arbitrary addresses even when the requested rows are fixed in advance.

## A reachable label without advice for an interior start

For (2) keep the same bounded reference sums \(P_t\) and write the actual state as \(s+P_t+e_t\), with \(|e_t|\le H\). At slot \(i\), form a transition matrix on the \(2H+1\) correction values. Send a proposed value \(e\) to the integer obtained by clipping \(f_i(s+P_{i-1}+e)-s-P_i\) to \([-H,H]\). This follows the actual correction trajectory from \(e=0\). Every proposed state at which the letter is evaluated lies in \([H,N-H]\), because \(|P_{i-1}|\le H\) and \(s\in[3H,N-3H]\). Conditional on a fixed value of \(P_{i-1}\), determining a matrix entry takes at most two \(d\)-read evaluations, one at the proposed state and one at \(z\). Interpolating the indicator for \(P_{i-1}\) adds at most \(2Hd\) to the degree. Thus each matrix entry has a real extension of degree at most \((2H+2)d\).

If the letter is a translation on \([H,N-H]\), this matrix is identity. Every nontranslation on this interval flattens a core edge, which is in the image of the full preceding prefix, and therefore expends a unit of rank. At most \(H\) matrix differences from identity are nonzero on a promised table. Expanding the matrix product and retaining ordered terms of length at most \(H\) represents its entries correctly on the promise. Reading the final state at the probed layer adds another \(2Hd\) from interpolation over \(P_t\). Hence every queried label has an advice-free real extension of degree at most \(2H(H+2)d\). [Sparse product method](nonexpansive-read-horizon.md#exact-degree-for-interior-starts)

Now the verified leaf polynomial equals one on the promise by exact extraction, and vanishes off it by the same witness-cell product. It represents the all-rows-nonempty predicate precisely on the full Boolean cube, with degree at most \(2H(H+2)dP+Q+m\). That predicate has multilinear degree \(mB\), as seen by multiplying the \(m\) row-OR polynomials on disjoint variables. This proves (2), regardless of the number of revisits or the horizon.

## An advice-free bound for an interior start

If the singleton start \(s\) is in \([4H,N-4H]\), every reachable-cut label has a polynomial extension of degree
\[
 \Delta=\bigl(H(4H+2)+4H\bigr)d .
\]
Consequently deterministic exact extraction implies \(\Delta P+Q\ge m(B-1)\), without a factor depending on \(T\).

Use the exact interior-product argument of [the read and horizon bounds](nonexpansive-read-horizon.md#exact-degree-for-interior-starts). For a current integer correction \(e\in[-H,H]\), its candidate physical state \(s+P_{i-1}+e\) belongs to the common image core \([H,N-H]\). At step \(i\) compute its new correction using \(f_i(s+P_{i-1}+e)-(s+P_i)\) clipped into \([-H,H]\). This is a finite deterministic transition matrix \(A_i\) on corrections. Fixing \(P_{i-1}\) leaves at most two point evaluations \(f_i(s+P_{i-1}+e)\) and \(f_i(z)\) to determine a matrix entry. Read those with at most \(2d\) queries, then interpolate over \(P_{i-1}\). This gives entries of degree at most \((4H+2)d\). For a whole-letter decoder the entry bound improves to \((2H+1)d\).

When the prefix loses no rank at step \(i\), the letter translates on the whole previous image, so \(A_i=I\) on that input. At most \(H\) indices per input have \(A_i\ne I\). Expanding the ordered product as a sum of products of differences \(A_i-I\), every term of length greater than \(H\) vanishes on the promise. The truncated sum therefore gives the distribution matrix on corrections with degree at most \(H(4H+2)d\). An equality with the target state is a function of the final correction and \(P_t\), adding at most \(2Hd\) to the degree. Evaluating at initial correction zero gives the stated forward cut labels. For an exact extractor the verification polynomial for this advice-free cut equals the nonempty-row predicate on the whole cube. The monomial containing all \(mB\) variables has nonzero coefficient in that predicate's unique multilinear polynomial. Thus \(\Delta P+Q+m\ge mB\).

## Compact raw verifiers

The lower bound does not require rank and safety on all raw tables. Fix \(m\) active rows; additional rows may be fixed to a public nonempty pattern. Besides the singleton tables on the active rows, use the following compact family. Choose a field \(\mathbb F_{2^M}\) with \(2^M\ge \max(mB,8D^2)\). Give the \(mB\) active cells distinct field arguments. A table is specified by a field polynomial of degree less than \(D\) and an integer \(j\in[0,2^M]\). Set a cell to one if its field evaluation, read as an \(M\)-bit integer in the chosen bit basis, is less than \(j\). The field and indexing are public. A table uses \(O(DM)\) bits of coefficients and threshold and a Boolean evaluator of size polynomial in \(D+M\).

Uniform coefficients give independent uniform field values at any at most \(D\) distinct cells by polynomial interpolation. Thus these tables reproduce all degree-\(D\) raw moments of independent Bernoulli-\(u\) cells for every grid point \(u=j/2^M\). It suffices to require the rank bound on the tables in this family that have no empty active row, plus the singleton tables. Safety and the extraction guarantee are used on the singleton tables. The proof on each grid family still gives \(G_a\in[0,1]\) pointwise, since the defect bound makes guessed labels Boolean on positive tables and the output check vanishes on tables with an empty row. Matching moments yields \(p_a(u)\in[0,1]\) at every grid point. On \([0,1]\), the first-derivative Markov inequality bounds \(\|p'_a\|_\infty\le2D^2\|p_a\|_\infty\). Comparing a maximizer of \(|p_a|\) to the nearest grid point gives \(\|p_a\|_\infty\le2\). The same singleton count then proves (1) with an extra factor 2.

When \(B=2^b\), it suffices also to require safety, rank and extraction only on a compact family of singleton tables. Evaluate a uniform field polynomial of degree less than \(D\) at the row addresses and take \(b\) of the output bits as the unique marked column in that row. The field has at least \(m\) elements and at least \(b\) bits per element. Any monomial of degree at most \(D\) queries cells in at most \(D\) distinct rows. Its expectation under this family is exactly that under independent uniform singleton rows. Thus the expected \(\sum_a G_a\) on this compact singleton family is at least \(\eta\), and the matched expectation on independent singleton rows gives the same lower bound.

For a concrete regime take \(B=2^n\), assume \(H,d,p,q,\log(T+1),\log(N+1)\) have fixed polynomial bounds in \(n\), and choose a polynomial number \(m\) of active rows with \(m n\) dominating the logarithm of the advice bound. Then \(D=m(2Hdp+q+1)\) and \(M=O(n+\log(m+D+2))\) are polynomial in \(n\). Every table in the required families has a polynomial-size ordinary cell evaluator, and a constant-success per-row extraction algorithm with those budgets is impossible for at least one such table and a valid cut. The evaluator is available through raw queries. The result does not bound an algorithm that inspects the evaluator's description.

## Scope

The [unique-witness shared clock](shared-witness-cut-cost.md) can have constant defect and reveal every unique witness, since its rank and label guarantees have a stronger cardinality promise. Inequality (1) relies on a defect bound on all nonempty rows, or on the stated compact moment families, which include rows with many marks. A single cap scan can reveal a witness in one nonempty row even with defect one. Its \(T=B\) possible correction times can carry one witness address, and (1) permits this. The obstruction comes from needing one cut for many independently varying rows while the complete list of rank-loss times has limited length. The argument does not use a prescribed order of the cuts' probes or a prescribed chronology of row reads.
