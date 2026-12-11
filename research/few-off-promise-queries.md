# Polynomial query time with logarithmically many off-promise queries

Fix a disjoint NP pair \(U,V\). A separator \(S\) contains \(U\) and
avoids \(V\). For a deterministic oracle computation, count distinct
queried words outside \(U\cup V\) along the actual run. The machine may
make polynomially many queries in total and need not recognize which of
its queries lie outside the promise.

**Theorem.** Suppose that for every separator \(S\) there is a
deterministic polynomial-time oracle machine \(M_S\) deciding \(H\) with
oracle \(S\), such that on every input of length \(n\) its actual run
queries \(O(\log(n+2))\) distinct words outside \(U\cup V\). The machine
and the budget constant may both depend on \(S\). Then
\(H\in\mathsf{NP}\cap\mathsf{coNP}\). If \(H\) is decidable and lies
outside this intersection, there is a computable separator \(S\) for
which no such machine exists. This applies to SAT when
\(\mathsf{NP}\ne\mathsf{coNP}\). The converse for SAT follows from the
unique separator of \((\mathrm{SAT},\overline{\mathrm{SAT}})\) under
\(\mathsf{NP}=\mathsf{coNP}\).

## Polynomial certificates for all feasible executions

Fix one clocked machine that computes \(H\) with every separator and
satisfies the budget on all such runs. A certificate claiming output
\(b\) is a finite partial unfolding of its binary query tree for the
given input. At deterministic steps the verifier simulates the machine.
At each query, one of three types of node is permitted.

1. Both answer branches are included.
2. Only the answer used previously for that word on the same branch is
   included, and the verifier checks the previous query and answer.
3. Only the answer forced by membership in \(U\) or \(V\) is included,
   with the corresponding NP witness checked by the verifier.

Every certificate leaf must be a real halting computation with output
\(b\). Checking each node uses polynomial time in the input length and
certificate size. For any separator, its run is present in a verified
tree, since the verifier never permits omission of the answer that a
separator supplies along that run. In particular, the separator \(U\)
gives a run for each input, so only its true outcome can be certified.

For completeness, take the pruned tree obtained by using rule 2 for
repeated queries and rule 3 for new promised queries. Use rule 1 for
every other query. Every remaining root-to-leaf path is feasible. Its
repeated answers agree and its promised answers agree with the pair,
so the separator formed by \(U\) and the finitely listed positive
answers realizes that path. The number of binary branches on any path
is exactly the number of distinct queried words outside \(U\cup V\).
With budget \(k\), the number of leaves is at most \(2^k\). If the
clock bound is \(p(n)\), the sum of the lengths of all paths is at most
\(p(n)2^k\), bounding the size of the whole tree before witness labels.
Query and witness lengths are polynomial in \(n\). Thus \(k=O(\log
(n+2))\) gives a polynomial certificate for either outcome.

This reasoning applies whenever the number of feasible query-tree
leaves is polynomial. The budget gives a sufficient condition. It permits
an execution with a polynomial number of promised queries and includes
the usual smart reductions as the zero-budget case. [Miloschewsky, Podder and Rudolph, §1 on smart and robust oracle access](https://arxiv.org/html/2609.07945v1#S1)

## Finite diagonalization with a semantic budget

Enumerate all clocked machines together with integer constants for
their logarithmic budgets. Maintain a finite answer table compatible
with a separator. At stage \(i\), search for one compatible transcript
on which candidate \(i\) either gives the wrong outcome or exceeds its
budget. A transcript on either kind of run fixes that violation for
every separator extending its answers, because both its output and the
set of distinct queried words are determined by that run.

If no such transcript exists, substituting the current table's answers
before consulting the oracle gives a machine that works for all
separators. Each resulting run is an old run with a compatible
separator whose values on the table are fixed, and the set of genuine
queries is a subset of its original query set. Thus budget and
correctness both carry over, and the preceding certificates put \(H\)
in \(\mathsf{NP}\cap\mathsf{coNP}\).

Otherwise, append the offending answers. If this happens at every
stage, the union of the tables extends to a separator that defeats every
machine-and-budget pair on correctness or budget. This proves the first
claim. For the second, facts about the budget and the correctness of a
finite transcript are decidable because \(U,V,H\) are decidable. Search
over all finite inputs and transcripts. A finite violating transcript
must exist at each stage by the preceding paragraph and the hypothesis
on \(H\), so the search terminates. Also assign the first as-yet
unpinned word in length-lexicographic order at each stage the membership
bit of \(U\). The resulting separator is decidable by waiting until
the queried word has an assigned bit.

The accompanying [Lean source](SeparatorTranscript.lean) formalizes the
finite transcript argument for Boolean output functions. To apply its
finite-prefix diagonalization to the budget condition, use as the
machine output the Boolean test for the conjunction of correctness and
the budget on the selected run. This Boolean function still has finite
oracle dependence, and the true reference output is the constant \(1\).
The [query-tree proof](PrunedSeparatorTree.lean) verifies that the
pruned leaf outputs are exactly the feasible outcomes and that a tree
of height \(d\) with per-path budget \(k\) has at most \(d\,2^k\)
pruned nodes. The polynomial encoding and runtime bounds for machines
and NP witnesses are proved in the text.
