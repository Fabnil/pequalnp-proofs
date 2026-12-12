# Quantitative constants and limits of simultaneous exact restrictions

Write \(L\) for the number of relevant letters of a safe two-shift clock of full rank at least two and with the top state forbidden, using all \(T\) letters for both polarities or just the suffix for the polarity one on nonempty. Let \(d\) be their raw query cap. For \(2\le k<B\), choose a uniform \(k\)-set of active cells in each row independently, and set all other cells to zero. Fix the restriction before the input. Rename the surviving cells within each row as columns \(1,\ldots,k\). The restriction preserves the no-empty predicate and the rank and safety promises.

If the original decision tree repeatedly queries a cell on a path, bypass the repeat using the known answer. If a restricted path has \(k\) distinct active reads, some prefix ends at its \(k\)-th active read. A script records just the positions and answer bits of the first \(k-1\) active reads and the position of the last active read. The last read's answer is immaterial. All unrecorded answers up to the last read are zero, so the script determines its raw cells. The probability that its \(k\) listed cells are all active is at most \((k/B)^k\): in each row multiply the successive fractions \((k-j)/(B-j)\le k/B\). Thus the chance that any relevant letter has more than \(k-1\) active reads is at most
\[
 L\,2^{k-1}\binom dk(k/B)^k\le L(2e d/B)^k.
\tag{1}
\]
Only the first \(k\) distinct reads are counted, even though the same adaptive tree can have exponentially many leaves.

Put \(w_k=\lfloor m/[16(2^{k-1}-1)^2]\rfloor\). If the supply of letters satisfies
\[
 \log_2(L+1)+2k+2\log_2(1+H_{2L+1})<w_k ,
\tag{2}
\]
where \(H_n=\sum_{j=1}^n1/j\), then (1) must be at least one. Indeed otherwise a fixed published choice of active coordinates would reduce each letter to \(k-1\) reads. The [cover from the clipping rules](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds) has at most \(L+1\) sound comparisons of one or two integer scores bounded by \(2L+1\). With degree below \(k\) there are no hidden monomials on the logical columns. Applying the [phase estimate](mixed-threshold-support.md) with \(h=0\) and Rao–Yehudayoff's block law yields
\[
 2^{-w_k}\le (L+1)4^k(1+H_{2L+1})^2 4^{-w_k},
\]
contrary to (2). For \(k=\lfloor \log_2(m)/2-2\log_2\log_2 m\rfloor\), \(w_k=\Omega(\log^4m)\). Thus at \(L\le m^C\) and \(B\ge k\), the read cap satisfies \(d/B\ge (2e)^{-1}2^{-2C-o(1)}\). In particular \(d=\Omega_C(B)\) for \(B=m\). The same choice gives \(\log_2(L+1)\ge ((1-\beta)/2-o(1))\log_2^2m\) if \(B=m\) and \(d\le m^\beta\) with fixed \(\beta<1\). For that last deduction it suffices to assume \(\log_2(L+1)=O(\log^2m)\), since larger values already satisfy the claim.

## A binomial-tail refinement

For \(d<B\), a sharper bound on the failure probability is
\[
 \frac{B+1}{B+1-d}\,L\,2^{k-1}\Pr[\operatorname{Bin}(d,k/B)\ge k].
\tag{3}
\]
To prove this, retain the exact active/inactive pattern in each script. Let \(p=k/B\) and compare with a law where every raw cell is active independently with probability \(p\). A script with \(j_i\) tested distinct cells and \(a_i\) active cells in row \(i\) has likelihood ratio
\[
 \prod_i \frac{\Pr[\operatorname{Bin}(B-j_i,p)=k-a_i]}
                   {\Pr[\operatorname{Bin}(B,p)=k]}.
\]
Write \(b_n=\max_a\Pr[\operatorname{Bin}(n,p)=a]\). At a mode \(a\) of the length-\(n\) binomial, the masses at \(a,a+1\) after one more trial are respectively \(b_n(n+1)(1-p)/(n+1-a)\) and \(b_n(n+1)p/(a+1)\). Their largest value is at least their weighted average with weights \(n+1-a\) and \(a+1\), hence \(b_{n+1}\ge b_n(n+1)/(n+2)\). This includes endpoint modes by the same formulas. Since \(k\) is a mode at length \(B\) for \(p=k/B\), the likelihood ratio is at most
\[
 \prod_i\frac{B+1}{B+1-j_i}\le\frac{B+1}{B+1-d},
\]
where \(\prod_i(1-u_i)\ge1-\sum_i u_i\) for the numbers \(u_i=j_i/(B+1)\). Under the independent law, the script probabilities, summed over ending positions and active position sets, give the probability of a \(k\)-th success by time \(d\). There are at most \(2^{k-1}\) bit strings of answers per active position set. This proves (3) by the union bound.

With \(d/B\to\delta\in(0,1)\), the exponential moment bound on the binomial tail gives the necessary condition
\[
 \log_2 L\ge k\log_2\frac{1}{2\delta e^{1-\delta}}-O(1)+o(k)
\]
when (2) holds. For \(B=m\) and \(L\le m^C\), this requires the limiting \(d/B\) to be at least the root \(x\in(0,1)\) of \(x e^{1-x}=2^{-2C-1}\). For nonadaptive letters the factor \(2^{k-1}\) in (3) may be omitted because each letter has one fixed raw query list. For a letter confined to a predetermined row, (1) sharpens to \(2^{k-1}\binom dk/\binom Bk\) per letter, because all \(k\) selected cells of that row must coincide with the \(k\) script cells.

## What the exact-restriction argument can attain

For a fixed physical row take letters evaluating conjunctions of negative literals on predetermined \(d\)-subsets \(D\) of its columns. A uniformly random \(D\) contains any given \(k\)-mask with probability \(\binom dk/\binom Bk\). A union bound gives a collection of at most
\[
 \left\lceil(1+\ln\tbinom Bk)\frac{\binom Bk}{\binom dk}\right\rceil
\]
such letters for which every \(k\)-mask in that row is contained in one \(D\). After any independent row-mask restriction that letter is the Boolean polynomial for an all-zero test on all \(k\) active bits in its row. In particular its restricted degree is \(k\). At \(d=\delta B\), \(B=m\), and \(k=(1/2-o(1))\log_2m\), this example uses \(m^{(1/2)\log_2(1/\delta)+o(1)}\) letters. Thus the dependence of the ratio \(d/B\) on the horizon exponent \(C\) is sharp up to an absolute factor for simultaneous degree reduction of arbitrary letter families. These example letters are a restriction obstruction without an assertion of clock safety.

Choosing one *common* mask in all rows does not give the same exact restriction result. For each column \(j\), use one tree whose address bits lie in distinct rows of \(j\). They index the possible \((k-1)\)-subsets \(D\) of other columns. When the anchor bit in \(j\) is one and the address is valid, the tree evaluates the conjunction of one nominated raw bit in each column of \(D\); otherwise its output is zero. Choose a separate row of \(j\) for the anchor. The depth is at most \(k+\lceil\log_2\binom{B-1}{k-1}\rceil\). For each common mask \(A\) and \(j\in A\), only the address for \(D=A\setminus\{j\}\) can contribute after restriction. The output is its address indicator times the anchor bit times the conjunction at that \(D\). This has a nonzero monomial using every active column. The construction uses \(B\) letters and enough rows for the address bits. In particular it uses only polynomially many letters of depth \(O(\log^2m)\) for \(B=m\) and \(k\) of order \(\log m\). Independent row masks prevent this use of a single always-active address column.
