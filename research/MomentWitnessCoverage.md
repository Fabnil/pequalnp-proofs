# Additive profiles that force witness coverage

Let $X$ be a finite set of $N$ inputs, each with two distinct
legal witness options. A subboard may include either, both, or neither.
The contributions of the first and second options at $i\in X$ are
$a_i,b_i$ in an additive commutative monoid $G$.
For $U,V\subseteq X$ its profile is
$$
 \Phi(U,V)=\sum_{i\in U}a_i+\sum_{i\in V}b_i.
$$
The selector of mask $S\subseteq X$ uses first options at $S$
and second options elsewhere. Say its profile *forces coverage*
if every subboard with profile $\Phi(S,X\setminus S)$
has at least one option at every $i$. The profile may depend
arbitrarily on $S$, and different masks may have the same
complete profile.

**Theorem.** The first-option partial sum $S\mapsto\sum_{i\in S}a_i$
is injective on the masks whose profiles force coverage. In particular,
the number of such masks is at most the number of attainable partial
sums. The second-option statement follows upon exchanging the options.

To prove this, fix a mask $S$ whose profile forces coverage.
If $\sum_{i\in U}a_i=\sum_{i\in S}a_i$, replace just its first
options by the options at $U$, keeping $X\setminus S$ unchanged.
The result still has profile $\Phi(S,X\setminus S)$, so
$U\cup(X\setminus S)=X$ and $S\subseteq U$.
If $U$ is a second forcing mask, the reverse inclusion follows
the same way. This proof only needs addition and equality.
[Lean coverage and cardinality theorems](MomentWitnessCoverage.lean)

The same bound applies after fixing any other contributions in
the board, and in particular after restricting each of several
fibres to two legal alternatives and holding all other fibres
fixed. The profile may also be one of many values accepted by
the verifier. It is enough that every subboard with that particular
value must cover $X$. Requiring exactly one per fibre implies
the coverage hypothesis.

## Size consequences

For $G=\mathbb Z^D$, the fraction of the $2^N$ independent
selector masks whose profiles force coverage is at most
$$
 2^{-N}\prod_{j=1}^D\left(1+\sum_{i\in X}|(a_i)_j|\right).
\tag{1}
$$
Each coordinate ranges between the sum of its negative entries
and the sum of its positive entries. If all entries have magnitude
at most $2^b$, (1) is at most
$2^{-N}(1+N2^b)^D$.
For $N=2^n$, polynomial $D,b$ in the address length $n$
allows a fraction at most $2^{-2^n+\operatorname{poly}(n)}$.
This bound holds before charging the cost of evaluating the features.
If the profile is reduced modulo $q$ in each coordinate,
the fraction is at most $q^D/2^N$.

For bounded integer entries there is also a concentration bound.
Let $B\ge1$ bound their magnitudes, $D\ge1$, and $\eta\in(0,1)$.
Under a uniform mask, Hoeffding's inequality and the union bound
put all $D$ partial sums within
$B\sqrt{(N/2)\log(2D/\eta)}$ of their respective means with
probability at least $1-\eta$. The number of forcing masks
inside these intervals is at most the number of integer vectors
in the intervals. Therefore the forcing probability is at most
$$
 \eta+2^{-N}\bigl(1+B\sqrt{2N\log(2D/\eta)}\bigr)^D.
\tag{2}
$$
For binary entries, forcing coverage for every mask needs
$D\ge (2-o(1))N/\log_2N$. To see this, $D>N$ already suffices
for the lower bound, and for $D\le N$ take $\eta=1/N$
and logs in (2).

## Witness-independent features

If both options at $i$ have the same column $a_i$, then
every selector has the same profile. In a cancellative additive
monoid, that profile forces coverage exactly when the subset
sums of the columns are all distinct. Necessity is the theorem.
For sufficiency, any subboard with the same profile satisfies
$$
 \sum_{i\in U\cap V}a_i=\sum_{i\in X\setminus(U\cup V)}a_i
$$
by splitting its count into the covered set and duplicate set
and cancelling the covered set. Distinct subset sums imply that
the two disjoint sets in this equality are both empty. Thus
there is exactly one legal witness in each fibre.
[Lean equivalence](MomentWitnessCoverage.lean)

The special case recovers the classical binary detecting-matrix
problem. A detecting matrix for $N$ columns supplies identical
columns on both options and forces coverage with
$(2+o(1))N/\log_2 N$ binary rows. This matches the leading term
of (2) for universal coverage, even though (2) allows different
columns on the two options. The result here also bounds the
fraction of selectors covered by witness-dependent columns.
[Classical detecting matrices](https://doi.org/10.4153/CMB-1965-034-2)
· [Determining families and the asymptotic constant](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/determination-of-a-subset-from-certain-combinatorial-properties/3C5AA2421EC1EE60B061DE41FDA824A4)

Separate injectivity of the two slices is insufficient when the
columns differ. For two fibres, take $(a_1,a_2)=(1,2)$ and
$(b_1,b_2)=(2,1)$. Both have distinct subset sums, but the
selector $(U,V)=(\{1\},\{2\})$ has the same profile as
$(U,V)=(\{2\},\varnothing)$, which misses fibre 1.

## Scope for witness selection

This bounds a direct route from exact moment synthesis to pinned
witness selection. A small additive profile cannot preserve all
independent choices of a continuation and force every representative
to cover all pinned inputs. The argument permits a different
target profile for each choice and still applies if the reduction
would accept duplicate witnesses. It leaves open the use of
globally constrained subboards, nonadditive tests, or a separate
procedure that identifies one special profile.

Lean checks the one-slice replacement, the injection and cardinality
bound, and the label-independent equivalence. The integer range
bound and concentration estimate are given above. Replay with
the project's Lean and Mathlib versions using `lake env lean /path/to/MomentWitnessCoverage.lean`.
