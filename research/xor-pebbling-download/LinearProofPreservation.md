# Parity-preservation certificates in resolution over parities

The two-switch compiler transfers hard formulas for resolution over parities. In every construction below the retained clauses have width at most three, the setup uses ordinary width-six resolution without $A$, and the full parity cube survives the download. The widths of the loss CNFs are specified separately.

## Intervalizing arbitrary clause width

Given a CNF $F$, give every literal occurrence $L_i$ a fresh alias $z_i$. Use one central clause on the positive aliases of each original clause. Add the implication $\neg z_i\lor L_i$ for each occurrence. Order the central clauses first, then put the implications in contiguous blocks by original signed literal. Each original sign occupies one interval, and each alias sign has a singleton occurrence. Use an empty interval for an absent sign. There are linearly many gaps and variables in the number of original literal incidences.

Apply the full-old-image interval compiler and packed layout. The direct loss CNF distributes the OR of the covering options at each gap with $p_a$ fixed to zero. This adds at most $2^k$ clauses per central gap of width $k$ and at most four per implication gap. The signed projection uses complementary selector parities for each interval pair, then $z_i\mapsto L_i$. Every loss clause becomes a source axiom or a tautology. Conversely, taking the first selector factor in each term gives all alias-formula clauses verbatim on those coordinates. Resolving each central clause with its links derives its original clause one literal at a time. Thus polynomial ordinary resolution proofs of the source give polynomial ordinary resolution proofs of the loss formula whenever the latter has polynomial size.

## The affine proof pullback

A signed substitution sends a linear form over $\mathbb F_2$ to an affine form. Cancel repeated variables and move the constant to the right-hand side. Opposite equations map to opposite equations. Semantic weakening persists under this substitution.

Maintain derivable subclauses of nontautological image lines, skipping tautologies. At a nonconstant pivot with nontautological parents, resolve if both representatives retain their pivot, and otherwise reuse the pivot-free representative. A constant pivot selects the side where that pivot equation is false. If a parent image is tautological but the conclusion image is not, the other parent image entails the conclusion: when its pivot holds, the tautological parent must satisfy its nonpivot part. One weakening suffices. If both parent images are tautological then the projected conclusion is tautological. The resulting proof in the repository's rule system has at most the original number of lines.

For a parity decision DAG, compose each node label and branch form with the substitution. Contract a constant query to its possible branch. Semantic implications are preserved across these contracted paths. At a sink where the projected clause is a tautology, the projected affine label is inconsistent and one can use any source axiom there. Hence neither size nor depth increases. This argument uses the parity decision DAG model for the size-depth bounds below.

## Unrestricted refutations from binary pigeonhole

For $n=2^\ell$, $\ell\ge32$, take the binary pigeonhole formula with $n+1$ pigeons. It has $n\binom{n+1}{2}=\Theta(n^3)$ clauses of width $2\ell$ and $\Theta(n^3\ell)$ literal occurrences. The packed pyramid has $\Theta(n^3\ell)$ vertices. The direct loss formula has $\Theta(n^5)$ clauses and $\Theta(n^5\ell)$ literal occurrences. The projection and the repository theorem L036 give more than $\exp(n/(32768\ell^2))$ lines for any $\mathrm{IsLinRefutation}$ of this loss formula, with no depth restriction. [Braun, Theorem 1.1](https://arxiv.org/abs/2609.23015) · [Upstream Lean theorem L036](https://github.com/open-goat/pequalnp-proofs/blob/main/lean/PEqualNP/ProofComplexity/L036.lean)

An extended encoding has one fresh choice variable per covering option at each gap, a clause requiring at least one choice and two implications from each choice to its parity literals. This has the same existential projection onto the parity bits. Mapping each fresh variable to its corresponding source literal sends those implications to tautologies and sends the choice clause to the source gap clause. This separate encoding has $\Theta(n^3\ell)$ literal incidences and yields the same lower bound.

## Constant width and restricted depth

Apply the alias construction to the three-bit majority lift of cubic expander Tseitin. Each polarity of majority has a width-two CNF with three clauses, so each lifted Tseitin clause expands into at most 27 clauses of width at most six. The direct loss CNF and the pyramid have linear size in the source vertex parameter $n$. For a parity decision DAG of size $S$ and depth $D$, the pullback and the lifting theorem give $S=\Omega(n^2)$ and $(D+1)\log S=\Omega(n^2)$. Thus $D=O(n^{2-\epsilon})$ forces $S=\exp(\Omega(n^\epsilon))$, even for these width-six direct loss CNFs. [Itsykson, Podolskii and Shekhovtsov, Corollary 1.3 and Theorem 1.6](https://drops.dagstuhl.de/storage/00lipics/lipics-vol383-ccc2026/html/LIPIcs.CCC.2026.13/LIPIcs.CCC.2026.13.html)

Their Theorem 6.4 gives a separate logarithmic-width family of polynomial size with polynomial ordinary resolution proofs. For its direct loss CNF the first-factor clauses and alias elimination still give polynomial ordinary resolution proofs. The pullback to the source requires $(D+1)\log S=\Omega(n^2/\log^2 n)$ in the parity decision DAG model, with $n$ measured in the source family.

[AffineRefutationPullback.lean](AffineRefutationPullback.lean) checks the full repository proof pullback, including preservation of line count. The intervalization, size counts, application of L036 and the depth argument are given in the text.
