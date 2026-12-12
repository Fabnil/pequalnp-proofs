# A read-cap lower bound for polynomial-length ordered clocks

The input is a raw \(m\times B\) Boolean table. Consider a fixed-probe clock over the two saturated unit shifts on a finite chain, with only its top state forbidden at the terminal layer. The state width, nonempty start set, horizon and probe are chosen before the input. Require safety and product rank at least two on every table. The probe label must be forced on every table and distinguish tables with an empty row from tables without one. Either polarity is permitted. At each address the letter decoder makes at most \(d\) adaptive raw reads and can compute arbitrarily between reads. The model is nonuniform.

**Theorem.** If \(B=m^\alpha\) up to integer rounding for fixed \(\alpha>0\), the horizon \(T\) and read cap obey
\[
 \log_2(T+2)+d\log_2 3
 \ \ge\ \frac{\alpha}{2}(\log_2 m)^2
          -O_\alpha(\log m\log\log m).
\tag{1}
\]
For \(B=m\) and \(T\) polynomial in \(mB\), this forces \(d\ge (1/(2\log_2 3)-o(1))(\log_2 m)^2\). In the polarity with probe one on no-empty tables, \(T\) in (1) can be replaced by the suffix horizon. The state width is unrestricted.

## Which support a clock can supply

At a fixed address the letter's signed height is a depth-\(d\) decision tree on raw bits. At a query of \(x\) with child functions \(p_0,p_1\), expand it as \(p_0-xp_0+xp_1\). Induction gives at most \(3^d\) terms before collecting repeated monomials. Reducing \(x^2=x\) and collecting coefficients can only decrease the support. Lean checks the evaluation identity and the term count, including repeated reads. Thus the nonconstant monomials of the relevant letters form a union of size at most \(T3^d\). [Lean](QueryTreeMonomialExpansion.lean) · [Axiom audit](query-tree-monomial-expansion-audit.log)

The fixed-probe rank-two clipping rules give a cover of the no-empty tables by at most \(T+1\) sound certificates, each with one or two integer comparisons. Each score is a signed height difference plus a public integer. Its nonconstant support lies in the union just counted. A height difference has magnitude at most \(T\). For strict comparison to zero, cap the public offset to \([-T,T+1]\) without affecting the predicate. Turn a weak integer comparison into a strict one by adding one before capping. Thus \(W=2T+1\) bounds the score values independently of the number of states or the polynomial coefficient weights. In the polarity whose probe is one on no-empty tables, every comparison uses only suffix letters, so all these bounds use the suffix length. [Clipping and both covers](ordered-rank-two-nof-clock.md#from-the-cover-to-the-two-clock-bounds) · [Finite clipping rules](OrderedRankTwoProbeCertificates.lean)

## Apply the lower bound on every active column set

Put \(b=\log_2 m\) and \(k=\lfloor b/2-2\log_2 b\rfloor\), which is between \(2\) and \(B\) for large \(m\). The block count \(w_k\) from the [mixed support theorem](mixed-threshold-support.md) is \(\Omega(b^4)\). If \(\log_2(T+2)\ge\alpha b^2/2\), (1) holds directly. Otherwise \(\log_2(T+2)=O_\alpha(b^2)\). Apply the mixed support theorem with \(s\le T+1\), \(J\le2\) and the value bound \(W=2T+1\). Its overhead is \(O_\alpha(b^2)\). Thus for every \(k\)-set \(A\) there are \(\Omega(b^4)\) distinct monomials whose used columns are exactly \(A\). Each monomial has a unique used-column set. Summing over \(A\) gives
\[
 T3^d\ \ge\ \Omega(b^4)\binom Bk .
\]
The binomial estimate \(\binom Bk\ge(B/k)^k\) and \(\log_2 B=\alpha b+o(1)\) now give (1). This proof uses only the suffix length for the suffix-only cover. Polynomial horizon gives \(\log_2(T+2)=O_\alpha(b)\), proving the read-cap lower bound.

The fixed-probe model, with rank and safety on the entire raw cube, is essential to the transfer. The predicate itself has a two-layer AND/OR circuit with unbounded fan-in. The earlier clock argument applied discrepancy on just one restriction with \(k>d\), which forces only order \(\log m\) reads for polynomial horizon. Here the signed phase expansion gives a quantitative cost for terms involving all active columns, even when \(k<d\), and their distinct column sets permit summing those costs. [Earlier clock bound](ordered-clock-linear-nof.md)

Rank one is a concrete counterexample to extending the bound unchanged. The previous \(O(mB)\)-letter construction uses one read per letter and merges the relevant paths on the inputs containing an empty row. The comparison cover used in this proof requires rank at least two on those inputs as well. [Rank-one construction](ordered-shift-defect-barrier.md#a-sharp-width-threshold-with-one-raw-read)
