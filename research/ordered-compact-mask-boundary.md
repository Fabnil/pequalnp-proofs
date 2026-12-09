# What a compact mask can preserve

In the [mixed common-setup model](ordered-adaptive-near-linear.md), the setup only sees the raw table and may ask relative \(\Sigma_2\) and \(C_{=}\mathsf P\) queries. The decoder receives its common advice and an address, then has raw access and relative \(C_{=}\mathsf P\) queries. Some compact samplers match the marked-prefix probabilities and fail the subsequent row restriction. Moreover, the setup can identify the entire table within a known compact family by a short sequence of quantified queries.

## Recovering a verifier from the table

Fix a known evaluator \(E(s,i)\) which, on an \(h\)-bit description \(s\) and a cell address \(i\) of length \(a\), computes a bit in time polynomial in \(h+a\). Allow a polynomial-time check for well-formed descriptions. Suppose the oracle table \(X\) has at least one such description. For a description prefix \(v\), the query
\[
\exists s\supseteq v\ \forall i\quad E(s,i)=X_i
\]
is a relative \(\Sigma_2\) query whose universal verifier reads one raw bit. Use a valid-address check or pad both tables with zeros. Test whether the current prefix can be extended by zero and choose zero if possible, otherwise choose one. In \(h\) queries this recovers a complete compatible description, including when several descriptions represent the same table. One extra query tests the initial promise if needed.

Consequently raw access to a table promised to lie in this family is equivalent, up to \(h\) setup queries, to providing a compatible description during preparation. For one direction, recover the description and run the algorithm on it. In the other direction, replace raw queries by evaluations of the supplied description. Hardwiring a description in a relative \(\Sigma_2\) verifier produces an ordinary \(\Sigma_2\) verifier. Hardwiring it in a relative GapP computation likewise preserves the counted paths and produces an ordinary GapP computation. This simulation puts no address queries in the setup. The statement concerns a declared description-length bound. The union of all nonuniform circuit-size bounds has no single fixed polynomial bound supplied to this procedure.

## Exact criterion for general circuit descriptions

Let the public size cap be \(b(n)=n^c\) with a fixed \(c\) large enough to encode a uniformly constructible polynomial-size counterexample circuit for some \(\Sigma_2\)-complete language on \(n\)-bit inputs. More generally one can allow the cap \(b\) as a unary parameter and charge polynomial time in \(n+b\). The verifier describes counterexample bits with a data address \(x\) of \(n\) bits, a row address \(u\) and a column address \(z\); the latter lengths are public and polynomially bounded. Valid circuit descriptions are padded to one known length. The output is \(\exists u\ \forall z\ [E(s,x,u,z)=0]\).

The following conditions are equivalent for this model.

1. There is a uniform polynomial-time common setup and decoder for all these verifiers. Setup may interleave raw access and relative \(\Sigma_2\) and \(C_{=}\mathsf P\) queries, has no selected data address, and produces polynomial-length advice. After receiving the address, the decoder uses raw access and relative \(C_{=}\mathsf P\). The verifier may be supplied explicitly or presented as a raw table with the compactness promise.
2. A \(\Sigma_2\)-complete language admits a \(\mathsf P^{C_{=}\mathsf P}\) decoder with polynomial-length advice generated from input length in \(\mathsf{FP}^{\Sigma_2\oplus C_{=}\mathsf P}\).

For necessity, take one polynomially constructible verifier circuit per length for the counterexample predicate of the complete language, with the block address equal to the entire input. Simulate the setup on this circuit to generate the length advice. Simulate the decoder using circuit evaluations in place of its raw table. For sufficiency, recover the verifier if needed. The addressed empty-row problem for an explicitly described circuit reduces in ordinary polynomial time to the complete language. Setup prepares the length advice for every target length up to the polynomial bound of this reduction and stores the recovered circuit. After the address is known, use the advice for the reduction's actual length. This adds only polynomially many common setup calls, independent of the address. The criterion is for a counting decoder. The known cut-evaluator upper bounds give a necessary condition via this criterion when simulating the corresponding graph model.

In particular, an unconditional failure of the compact counting-decoder scheme would separate these ordinary classes with generated advice. The collapse \(\mathsf P=\mathsf{NP}\) already yields a compact solver via description recovery followed by deterministic evaluation of the addressed \(\Sigma_2\) predicate.

## Entropy cost of the marked-prefix estimate

Suppose \(X\) has support of size \(S\). Assume \(\Pr[F\subseteq X]\le \rho^t\) for every \(t\)-element cell set \(F\). For each outcome \(x\) with at least \(t\) marks, choose \(t\) of its marked cells. That outcome has probability at most \(\rho^t\) because it belongs to the corresponding marked event. Hence
\[
\Pr[|X|\ge t]\le S\rho^t.
\tag{1}
\]
For a uniform seed pool this follows by counting seeds in one marked event. The bound applies after any fixed conditioning if the moment hypothesis is asserted for that conditional law.

The [signed expansion](ordered-signed-repair.md) bounds the total bad probability for \(S\) candidate width-\(r\) formulas, even at polynomial degree zero, by \(S(2r\rho)^t\) using the marked-prefix estimate. If the sampler always has at least \(t\) marks, (1) prevents this upper bound from being less than one. The candidate family with one exact compatibility CNF for each supported table already has \(S\) members. Its formula for \(x\) uses only unit clauses and admits only the model \(x\). These are precisely the candidate CNFs of the compact-identification query, after fixing the existential description. On every sampled base, its compatible formula rules out varying any mark downward. After conditioning on dormant cells, the same formula fixes every live mark. If the live part has at least \(t\) marks, there is no feasible model below that depth even for a constant nonzero polynomial.

The entropy cost applies to the proof's uniform probability claim. One can use a family of larger description length than a particular machine's witness budget in an oracle construction where no description is supplied. With explicit input, the algorithm's resource bound is polynomial in the description length as well as the address length.

## A single narrow Horn formula defeats a compact moment sampler

Let a table have \(N\ge k+1\) rows and \(W L\) cells per row, divided into \(W\) bins of \(L\) cells each. Let \(L\) be a power of two with \(NW\le L\). Assign distinct points \(a_{i,j}\in\mathbb F_L\) to the row-bin pairs. A degree-less-than-\(k\) polynomial \(f\in\mathbb F_L[T]\) specifies a table \(X_f\) by marking exactly the offset \(f(a_{i,j})\) in each bin \((i,j)\). The seed has \(k\log_2 L\) bits. Each cell is evaluated by polynomial evaluation in the represented field. Uniform coefficients give independent uniform evaluations at any at most \(k\) distinct points, by interpolation. A set of \(t\le k\) distinct cells therefore has joint marked probability \(L^{-t}\) when they are in distinct bins, or zero if two share a bin. Every row has exactly \(W\) marks. [Polynomial evaluation and bounded independence](https://www.cs.yale.edu/homes/aspnes/pinewiki/KwiseIndependence.html)

For each row \(i\), choose \(k\) anchor bins in distinct rows different from \(i\), using only the first \(k+1\) rows. For each seed polynomial \(f\) and each marked cell \(b\in X_f\) in row \(i\), include the Horn clause
\[
\left(\bigwedge_{a\text{ an anchor mark predicted by }f\text{ for }i} X_a\right)\longrightarrow X_b .
\tag{2}
\]
Every \(X_g\) satisfies all clauses. If the antecedent matches, \(f\) and \(g\) agree on the \(k\) distinct anchor-bin points, so they are equal. For the table \(X_f\), deleting any mark in row \(i\) without changing other rows falsifies its clause (2) because the antecedent lies outside that row. Thus the probability that the sampler gives an accepting table with even one freely downward row is zero. The formula is single and fixed, of width \(k+1\). Although its clause count can be exponential, a universal challenge names \(f\), a row and one bin. A polynomial-time verifier computes the corresponding clause and reads only its \(k+1\) raw cells. One can fix a binary field presentation in the verifier at each length, with size polynomial in \(\log L\).

For example use \(M=2^n\), \(B=4M^2\), \(W\) a power of two in \([16(n+1),32(n+1))\), \(k=W\), \(r=k+1\), \(K=\lfloor M/(32rW)\rfloor\), \(N=KM\), \(L=B/W\) and \(\rho=W/B\). Then \(N\ge k+1\), \(NW\le L\) and \(4Nr\rho/(1-\rho)\le1/2\) for sufficiently large \(n\). These are the hypotheses for the density and width in the [product-law downward row estimate](ordered-mixed-query-rounds.md#preserving-a-downward-cube-in-a-sparse-product-measure). The marked-prefix moment tests at depths up to \(k\) and the regular row weights survive the new sampler. The product-law bound on the probability of an accepting base with few free rows fails with probability one. Bounded-independence results on CNF acceptance concern bounded-size circuits and do not assert this downward property. [Braverman](https://www.cs.toronto.edu/~mbraverm/Papers/FoolAC0v7.pdf)

## The same sampler with sparse erasure descriptions

Take \(n\)-bit block addresses and \(M=2^n\) rows per block. Use the binned sampler on its declared variable blocks and fix all other blocks to one canonical mark per row. Extend descriptions to allow a list of whole blocks to erase, a list of protected marks to leave in those blocks, and a further list of individually deleted cells. If each list has length at most \(p(n)\), the description is polynomial for polynomial \(p,k,W\), and its cell evaluator is still polynomial. Encode lists with flags or padding to give a common length.

After the compatible description is recovered, an ordinary polynomial-time decoder can answer the addressed empty-row question. In a wholly erased block, the at most \(p(n)\) protected marks leave some row empty once \(M>p(n)\). In any other block, only rows named in the individual deletion list can have become empty. Enumerate their original \(W\) marker positions, or the single canonical mark in a fixed block, and check whether a row's entire list was deleted. Hence the compact sampler plus polynomial-size erasure patches admits a polynomial-query common setup and a plain deterministic decoder. This covers the whole-block repairs and polynomially many individual downward edits of the proof shape. The original same-table error bound uses exponentially many decoder addresses and would need many more free choices. The compact patch family makes no promise to contain those terminal cubes.

Lean verifies the finite weighted-support bound (1), the incompatible prefix budget, the Horn satisfaction of each polynomial sample and the forced persistence of every mark under edits confined to its row. The exact query simulation, the field sampling probabilities, the parameter estimates and the complexity-class equivalence are proved above as mathematical arguments. [Lean](OrderedCompactMask.lean) · [Axiom audit](ordered-compact-mask-audit.log)
