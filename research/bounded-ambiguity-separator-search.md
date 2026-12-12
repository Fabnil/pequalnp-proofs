# Halving witness ambiguity with small separators

Let \(V(x,y)\) be a fan-in-two Boolean verifier with \(n\) data ports, \(p\) witness ports and \(s\) gates. Assume that every row has at most \(K\) accepting witnesses and put \(B=n+p+s+K+2\). The bound holds on the entire data cube. Exact row counts can be unknown.

Assume a quantitative form of Mundici's H1. For every finite pair of verifiers whose existential languages are disjoint, when their total arity and gate count is \(D\), a separator of size at most \(AD^\gamma\) exists, for fixed \(A,\gamma\) with \(\gamma>1\). The usual polynomial bound in formula size implies this version with an adjusted exponent by Tseitin encoding. It covers nonuniform finite descriptions. The three-state separator construction gives an equivalent universal polynomial bound in terms of cut decoder size and address length. [Schöning and Torán, Sections 1 and 2](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06451/DagSemProc.06451.3/DagSemProc.06451.3.pdf) · [Three-state separator construction](three-state-separator-clock.md)

**Theorem.** Under this assumption, \(V\) has a nonuniform Boolean circuit that tests feasibility on every row and outputs a witness on every nonempty row. For \(K\ge1\) its size is at most
\[
B^{O_{A,\gamma}(K^{\log_2\gamma})}.
\]
The same bound suffices to enumerate all witnesses as a flagged list with possible repetitions. Polynomial-size verifiers of polylogarithmic ambiguity therefore have quasipolynomial-size witness and decision circuits under H1.

## The halving step

Let \(S_x=\{y:V(x,y)=1\}\), \(t=\lfloor K/2\rfloor+1\), and for each witness-coordinate tag \(i\) put
\[
 P_b(x,i)=[|\{y\in S_x:y_i=b\}|\ge t],\qquad b\in\{0,1\}.
\]
A certificate is a list of \(t\) accepted witnesses in strictly increasing binary order, each with bit \(b\) at \(i\). Verification uses \(t\) copies of \(V\), \(t-1\) comparisons, \(t\) bit multiplexers and a tag validity test. Invalid codes belong to neither side. Since \(2t>K\), these predicates are disjoint on the whole joint input cube.

Choose a separator \(\sigma(x,i)\) equal to one on \(P_0\) and zero on \(P_1\). The selected slice \(y_i=\sigma(x,i)\) has at most \(\lfloor K/2\rfloor\) witnesses. The union over all \(i\) misses at most one word: any missed word has \(y_i=1-\sigma(x,i)\) for every \(i\). This exception \(e(x)\) can be computed from \(p\) separator copies and checked directly by \(V\).
\[
 V'(x,i,y)=V(x,y)\land[i<p]\land[y_i=\sigma(x,i)]
\]
has the halved bound on **every** joint input. Run a solver for \(V'\) at each of the \(p\) tags and check \(e(x)\) as one more candidate. For enumeration, concatenate the child lists and add the flagged exception.

A single coordinate may miss all witnesses. Lowering the threshold to \(K/2\) for even \(K\) can make the predicates overlap, by splitting a full row evenly. A bound promised only on some inputs can also leave overlap on excluded rows. With \(K=1\), one excluded row with both bit values suffices. A domain membership circuit can first be included in the verifier.

## Circuit and address budgets

For \(p=0\) there is just the empty candidate. For \(K=0\) feasibility is constantly false. Otherwise \(d=\lfloor\log_2 K\rfloor\) rounds leave bound one. At that base, separate the two possible values of each bit of the unique witness, form the candidate and check it. [Schöning and Torán, Theorem 2.1](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06451/DagSemProc.06451.3/DagSemProc.06451.3.pdf#page=4)

At round \(j\) the verifier has \(n+j\lceil\log_2p\rceil\) data ports and still \(p\) witness ports. Let \(D_j\) be its total arity and gate count plus two. The pair costs \(O((K+1)D_j)\), including the certificate arities. With \(a\) data and tag bits and \(b=tp\) certificate bits, the separator graph has three states, rank two, horizon \(2^{a+b+2}\), and \(a+b+3\) layer bits. The decoder holds the two certificate checks and the phase and padding logic. One graph serves the whole data and tag cube. Its probe fixes the state and clock fields other than the data and tag. Each later decoder includes a charged copy of the preceding separator. Existence suffices at every round. Uniform compilation would require an algorithm that finds the separators. [Literal probes and clock decoder](three-state-separator-clock.md)

The tag test, bit multiplexer, original verifier and selected separator give
\[
 D_{j+1}\le C_A((K+1)D_j)^\gamma .
\]
Thus \(\log D_j=O_{A,\gamma}(\gamma^j\log B)\), using \(D_0,K+1\le B\). The base separator and all intermediate circuits have size at most \(B^{O_{A,\gamma}(\gamma^{d+1})}\). The recursion has at most \((p+1)^{d+1}\) nodes because each node needs one child per index. The remaining work per internal node uses \(p\) separator copies, one verifier copy and \(O((p+1)^2)\) gates for the exception and output selection. Keeping all flagged taps gives enumeration with the same estimate. The final log-size is
\[
 O_{A,\gamma}\!\bigl(\gamma^{d+1}\log B+(d+1)\log(p+1)\bigr)
 =O_{A,\gamma}\!\bigl(K^{\log_2\gamma}\log B\bigr).
\]

A polynomial-size verifier family of polylogarithmic ambiguity with search complexity above quasipolynomial would refute every universal polynomial cut bound for the rank-two separator graphs. This measures finite graph descriptions, including earlier separators. Constructing a uniform hard graph family would require an additional argument. At polynomial ambiguity the size recurrence is the obstacle to a polynomial-size solver.

## Ordered witness cuts and sparse covers

Use joint data \((X,J)\) and verifier \(V(X,Y)\land[Y\ge J]\). The comparator costs \(O(p)\) and the ambiguity stays at most \(K\). The feasibility output is the exact suffix predicate \(T(X,J)\). Substitution of \(J=0\) gives feasibility for the input \(X\). The existing padded four-state witness graph combines these two predicates with constant overhead into one coherent cut on the full \(n+p+6\)-port address. H1 therefore gives a sufficient condition for quasipolynomial full cuts for polylogarithmically ambiguous verifiers. [Exact suffix cut and padded schedule](symbolic-witness-frontier.md)

For pinned 3-CNF, the sparse promise transfer gives a cover on feasible pins with \(6(v+\ell)\) further gates, where \(v\) counts variables and \(\ell\) literal occurrences. For total pinned formulas the witness circuit supplies the total selector used in the original sparse reduction. [Promised and total sparse transfers](symbolic-witness-frontier.md)

For a concrete source family, let \(F_n:\{0,1\}^n\to\{0,1\}^{m(n)}\) be given by polynomial-size circuits whose fibers each have at most \((\log n)^c\) elements. Use \(F_n(Y)=X\) as the verifier. A gate-definition 3-CNF has unique auxiliary gate values for each \(Y\), so the formula has exactly the corresponding fiber size. The bounds give a quasipolynomial inversion circuit on the image of \(F_n\) under H1, and a single quasipolynomial ordered cut for the full pinned verifier. The fiber sizes may vary with the output, and the verifier just evaluates \(F_n\).

## A bounded number of census values

Suppose positive row counts take at most \(h\) distinct values, all at most \(K\). The list of counts can be advice. For the largest remaining count \(m\), certify \(m\) distinct witnesses in increasing order. Such a list is the entire row, so opposite bit claims about its first witness give disjoint predicates. Read the candidate with a separator and verify it. Remove every row where the check succeeds by adding a guard to the next verifier. All rows of count \(m\) are removed and each survivor retains its own count. Repeat in descending order. Success on a smaller row is also valid.

The recurrence with \(h\) steps gives \(B^{O_{A,\gamma}(\gamma^h)}\). For example, if each nonempty row of a pinned formula family has either one or \(n^2\) witnesses, H1 implies polynomial-size witness, feasibility and sparse-cover circuits even with the count omitted from the input. Applying this second bound to the four-state clock requires the same spectrum bound on the joint suffix rows \((X,J)\), since suffixes can introduce further counts.

[Lean](CensusLightSide.lean) checks heavy-side disjointness, coverage by the light slices and exception, local search composition, and uniqueness of the list at a maximal census. Circuit counts, addressing and asymptotic deductions are written proofs above.
