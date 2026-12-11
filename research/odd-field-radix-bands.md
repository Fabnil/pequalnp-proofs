# Radix bands in bounded-fibre ordered products

Fix a prime \(p\) and positive integers \(d,K,k\). A binary-indexed word on the full numerical chain of \(s\)-bit states has explicit coordinate polynomials of joint degree at most \(d\) over \(\mathbb F_p\). Every legal letter is Boolean-valued, nondecreasing and has fibres of size at most \(K\). A common partition into consecutive blocks of at most \(k\) state bits is supplied, and each output prefix ending at a block boundary reads only the input prefix ending there.

There are constants \(E_{\rm PH},E_{\rm CH}\) depending on \(p,d,K,k\) such that point endpoints on any clock interval and the canonical suffix cut for a polynomial-time taboo test are computable in the following uniform function classes.

- If \(d<p\), or if \(p=2\), the bound is \(\mathsf{FP}^{\Sigma_{E_{\rm PH}}^{\mathsf P}}\).
- In all cases the bound is \(\mathsf{FP}^{\mathsf C_{E_{\rm CH}}\mathsf P}\), where \(\mathsf C_0\mathsf P=\mathsf P\) and \(\mathsf C_{j+1}\mathsf P=\mathsf{PP}^{\mathsf C_j\mathsf P}\).

The state size and the horizon may be exponential in the description length. No assumption is made on full product rank. For a nondecreasing product its full rank is one exactly when its two extreme endpoints agree, so the same bounds apply to rank-one testing. The proof also applies over fixed finite extensions because Boolean values on full binary cubes give squarefree coefficients in the prime subfield.

The structural conclusion behind the algorithms is a statically identifiable partition into a bounded number of short exceptional blocks and long arithmetic bands. Each band of \(b\) bits, with its higher raw prefix fixed, acts as
\[
  X\longmapsto \left\lfloor\frac{X+r2^b}{c}\right\rfloor,\qquad
  1\le c\le K,\quad 0\le r<c .
\]
The divisor \(c\) and entering remainder \(r\) depend on the clock and higher prefix only. Every divisor in a band has odd part \(p^a\le d\), with \(p^0=1\). The divisor \(3\) really occurs for ternary cubic rows.

## Balanced windows

Split the queried clock interval into aligned subcubes and fix the high clock bits on one piece. The proof of the structural statement works on this entire clock cube, even at addresses outside the supplied trajectory.

For fixed clock and a uniformly random raw input, let \(c_i\) be the fibre size of its output prefix through block boundary \(i\). These sizes are at most \(K\), by counting the extensions of raw prefixes in a fibre and applying the full-letter cap. At a parent fibre of size \(c\), a block of \(a\) new bits partitions the \(c2^a\) raw extensions among output child fibres of sizes \(m_j\), where zero counts are included. The conditional increment of the size-biased mean is
\[
\mathbb E[c_i\mid\text{parent}]-c=\frac{\sum_j(m_j-c)^2}{2^a c}.
\]
An unequal split therefore contributes at least \(2/(2^k K)\). Telescoping shows that the sum of the probabilities of unequal splits over all block boundaries is at most \(C_0=(K-1)2^kK/2\), also after averaging over the clock. [Lean fibre potential](PrefixFibrePotential.lean)

Choose a constant window length \(L\) as specified below. For a row \(j\ge L\), let \(u_j\) be the last block boundary at or before \(j-L\), and \(v_j\) the first block boundary at or after \(j\). Call this window good at a raw point if the entire output subtree of its root through \(u_j\) has balanced splits up to \(v_j\). Its length is at most \(W=L+2k\). A bad root has a witnessed unequal split. Conditional on this root, the chance of sampling the parent of that split is at least \(1/(K2^W)\), since at least one raw prefix through its boundary maps to that parent. Each split boundary lies in at most \(2W+1\) such windows. Consequently \(\sum_j\Pr[\text{bad window at }j]\le K2^W(2W+1)C_0\).

At a good window with fibre size \(c\), let \(a\) be the first numerical raw prefix in the root fibre, at boundary \(u_j\). Its raw extensions through \(v_j\) are consecutive. Every output extension has exactly \(c\) raw preimages and their order is preserved. Thus, after subtracting the output root prefix, the normalized output on the window is
\[
Y\longmapsto \left\lfloor (Y-a2^{v_j-u_j})/c\right\rfloor .
\]
For the output bit in row \(j\) this is the parity of \(\lfloor (A-a2^{j-u_j})/c\rfloor\), where \(A\) is the raw input prefix through \(j\). This follows by dropping the raw and output suffixes of \(v_j-j\) bits. It holds for every raw extension of the given root fibre, even if \(j\) is inside a supplied block. [Lean digit identity](OrderedRadixBand.lean)

## Which divisors can persist

Write \(c=2^\alpha q\) with odd \(q\). Suppose \(q>1\). In the good window, pin the raw root to its first preimage \(a\). Within the following raw bits through \(j\), keep one free bit at numeric exponent \(\alpha\), and free bits at exponents \(\alpha+e,\alpha+2e,\ldots,\alpha+Me\) where \(e\) is the multiplicative order of \(2\) modulo \(q\). Set all other window bits to zero. This restriction is possible with \(L\ge\alpha+Me+1\). For the weight \(w\) of the \(M\) higher free bits and lower bit \(z\), the resulting quotient parity is
\[
\left\lfloor\bigl((q+1)w+z\bigr)/q\right\rfloor\bmod2.
\]
Indeed every higher selected weight after removing \(2^\alpha\) is even and congruent to \(1\) modulo \(q\), hence to \(q+1\) modulo \(2q\). Adding the low unit \(z\) changes the quotient's parity precisely when \((q+1)w\equiv q-1\pmod {2q}\). It changes the parity from zero to one there. The difference in \(z\) is therefore one residue class indicator modulo \(q\) on the weights \(w\).

Since the row has degree at most \(d\), this difference has degree at most \(d-1\) over \(\mathbb F_p\). By permutation symmetry of the \(M\) higher free bits and uniqueness of the multilinear representation, its value at \(w\) is \(\sum_{j=0}^{d-1}a_j\binom{w}{j}\) for \(0\le w\le M\). Fix a \(p\)-power \(P>d-1\) and choose \(M\ge P+q-1\). Each of these binomials is unchanged modulo \(p\) by adding \(P\), as \((1+Z)^P=1+Z^P\). Apply this equality to all \(q\) starting residues. The indicator is periodic with period \(P\), so \(q\mid P\). In particular \(q\) is a \(p\)-power. Its multilinear coefficient on \(q-1\) high free bits is the \((q-1)\)-st difference of the residue indicator. For \(q\) a \(p\)-power, \(\binom{q-1}{j}=(-1)^j\) in the field, so this difference is the sum of the indicator over a complete period, equal to one. Thus \(q-1\le d-1\). The choice of \(L\) for this test can be made simultaneously for every \(c\le K\).

## Extracting arithmetic bands

Also take \(2^L\ge4K\). Use labels \((c,e)\) with \(c\) an allowed divisor and \(0\le e<q=\operatorname{odd}(c)\). Define the last-bit table on \(L\) raw bits by
\[
 T_{c,e}(v)=\left\lfloor(2^L e+v)/c\right\rfloor\bmod2 .
\]
Distinct \(c\)'s have distinct tables because successive changes have spacing exactly \(c\), with at least two changes visible in the window. At the same \(c\), this parity pattern has period \(2c\), with exactly a run of \(c\) zeros followed by a run of \(c\) ones. Distinct \(e\)'s give distinct phases since \(\gcd(2^L,2c)=2^{\alpha+1}\). Here \(L-1\ge\alpha\).

For each row \(j\), compute a label test \(G_{j,c,e}\) by comparing the output row's entire truth table on raw bits \(j-L+1,\ldots,j\) with \(T_{c,e}\), with lower raw bits set to zero. This is a product of \(2^L\) literals of the specialized row polynomials and reads only the clock and raw prefix through \(j-L\). It has bounded degree, and at most one such test is one. At a good window, if \(B_j\) is the prefix through \(j-L\), the correct label is precisely
\[
c,\qquad
e=( B_j-a2^{j-L-u_j})\bmod q.
\]
The value of the actual row at all raw inputs extending that root fibre is given by its table.

At adjacent good windows the divisor stays the same and the residue changes by \(e_j=2e_{j-1}+x_{j-L}\pmod q\). The later root boundary belongs to the previous window. Passing from a balanced root of initial prefix \(a\) to a descendant \(w\) bits below it changes the initial prefix to \(2^w a+cy\), where \(y\) is the child's relative output. The added offset is divisible by \(q\). The one new bit in the prefix used by the table is \(x_{j-L}\), which proves the recurrence.

Mark the first \(L-1\) rows and each row on which any of the following symbolic identities fails on the whole joint binary cube:

- The sum of its label tests is one.
- The row equals the sum of the label indicators times their table values on its last \(L\) raw bits.
- No product of its label, the preceding row's label and the specified bit \(x_{j-L}\) can violate the displayed recurrence.

The first two tests apply where the table is defined. The adjacent test applies where both tables are defined. These are identities of bounded-degree polynomials and are decidable by squarefree coefficient comparison. The table for \(T_{c,e}\) uses only a constant number of bits. The products for the recurrence tests use any two labels whose divisors differ, or whose residues fail the recurrence at the specified bit. At any point with the relevant windows good all identities hold.

A nonzero Boolean-cube polynomial of degree at most \(D\) has support density at least \(2^{-D}\) by fixing the variables outside a maximal monomial. Take \(D\) to bound the degrees in all these tests. A row marked by a failed identity has bad-window probability at least \(2^{-D}\) in either its own window or its predecessor's union. Hence the number of marked rows is bounded by \(L-1+2^{D+1}K2^W(2W+1)C_0\). Widen each mark to its original block. The remaining runs of unmarked blocks give the claimed bands.

In one band the divisor is constant through its rows at each clock and raw input, by the tested recurrence. At its first row \(j\), the actual entering remainder modulo \(c\) is
\[
r=(2^{L-1}e_j+\overline{x}_{j-L+1,\ldots,j-1})\bmod c .
\]
It depends only on the higher prefix. The formula discards no remainder information because \(2^{L-1}q\) is divisible by \(c\), so the unknown dyadic part of the table's prefix offset cancels. At every consecutive row the local remainder updates as \(r\mapsto 2r+x_j\bmod c\) and the table outputs \(\lfloor(2r+x_j)/c\rfloor\). This follows by writing the table's numerator as twice its previous-window prefix plus \(x_j\), and using its label recurrence. Binary long division now gives exactly \(X\mapsto\lfloor(X+r2^b)/c\rfloor\) on the band. 

## Endpoint evaluation

At a short exceptional block the higher-prefix trajectory at a supplied clock makes its induced letter a computable ordered map on at most \(2^k\) states. The width-reduction algorithm for a bounded chain uses constantly many extra existential oracle levels. Find nonidentity slots by guessing their address. Normalize the image of the first nonidentity letter to its ordered image indices, padding with its maximum, and at any later nonidentity slot obtain the preceding image indices by finding the previous nonidentity slot. The normalized alphabet acts on a chain with one fewer state. Recursing gives the endpoint, since identity slots preserve those indices. [Bounded-block evaluation](bounded-fibre-block-triangular.md#endpoint-evaluation-and-its-oracle-budget)

For a band of \(b\) bits, write \(B=2^b\). If all its divisors are dyadic, after \(b\) nonidentity slots their product is a multiple of \(B\). The composition of their arithmetic maps has form \(\lfloor(X+Bz)/D\rfloor\), by directly composing floors, and is independent of \(X\in[0,B)\) whenever \(B\mid D\). Find the last \(b\) nonidentity slots using the higher-prefix evaluator and existential clock queries. Replay those slots from zero, or replay all available nonidentity slots from the true start when there are fewer. This takes one further existential level. Only a bounded number of bands and exceptional blocks occur, proving the fixed-level polynomial hierarchy bound in the dyadic case.

For general bands the same argument with \(D>B\) alone can leave an ambiguity of one output unit. An exact threshold test avoids forming the exponentially long product. For target time \(T\) and comparison \(X_T\ge h\) with \(1\le h<B\), define
\[
 v_t=h\prod_{t<u<T}c_u\bmod B,\qquad
 a_t=\lfloor c_t v_t/B\rfloor,\qquad w_t=c_t v_t\bmod B
\]
at every preceding transition \(t\) in the interval. These values are computed using only the counts of each of the at most \(K\) divisor types after \(t\) and modular exponentiation. Write \(r_t\) for the entering digit in the band at slot \(t\). If the threshold has not already been decided backwards at a later slot, it equals \(v_t\). Pulling it backwards through this letter gives \(c_t v_t-r_tB\). When \(r_t>a_t\) the comparison always succeeds. When \(r_t<a_t\) it always fails. When \(r_t=a_t\) the new threshold is \(w_t\), which succeeds immediately if zero and is otherwise the next undecided threshold. [Lean threshold arithmetic](OrderedRadixBand.lean)

Find the latest decisive slot, meaning \(r_t\ne a_t\) or \(w_t=0\). All slots after it have equality of the two digits and nonzero remainder, so the backward calculation above applies there. If no decisive slot exists, compare the initial band against \(h\prod_t c_t\bmod B\). A binary search over \(h\) recovers the exact band value.

If the higher-prefix point evaluator uses \(\mathsf C_e\mathsf P\), counting each type after a specified slot is a \(\#\mathsf P^{\mathsf C_e\mathsf P}\) function. Exact counts follow from polynomially many threshold-count queries in \(\mathsf C_{e+1}\mathsf P\) by binary search. The latest decisive slot can then be found with existential queries above that level, hence with \(\mathsf C_{e+2}\mathsf P\). All clock indices and counts use \(O(m+1)\) bits for an \(m\)-bit clock. Processing the bounded number of components proves the fixed-level counting bound. For a safe word, evaluating the exact suffix and comparing with the taboo predicate gives the coherent canonical suffix cut.

## The ternary divisor and full rank one

On an \(s\)-bit chain let a letter map \(x\mapsto\lfloor x/3\rfloor\). If \(x_\ell\) is the bit at position \(\ell\) from the bottom, put \(R_\ell=\lfloor x/2^{\ell+1}\rfloor\bmod3\). The output bit is \([R_\ell=2]+x_\ell[R_\ell=1]\). The prefix residue is an affine ternary sum of the higher input bits and the two residue indicators have degree two. Thus every bit is triangular cubic over \(\mathbb F_3\), with an explicit polynomial-size description. The two-high-bit prefix already has a triple fibre, and repeated division reaches full rank one after \(O(s)\) letters. For \(s\ge2\) every individual letter is nonconstant. This shows that the ternary extension needs the non-dyadic transport. [Lean quotient digit and indicator identities](OrderedRadixBand.lean)

The numerical digit and threshold identities are checked in Lean using standard axioms, along with the earlier finite fibre potential. The structural extraction, divisor obstruction, and counting hierarchy algorithm are written proofs. The dyadic case specializes to the earlier characteristic-two bounded-fibre result. At fibre cap two and joint degree three, a separate argument gives deterministic polynomial evaluation in the triangular case over odd fields. [Triangular cubic endpoint theorem](odd-cubic-two-fibre-cuts.md)
