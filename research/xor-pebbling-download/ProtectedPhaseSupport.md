# Phase support with a retained raw output

Let $C$ be a CNF with $s$ clauses of arbitrary width. Some raw variables form disjoint queried pairs. The phase input $p_i$ is the XOR of pair $i$. We also observe a fixed raw bit $q$, which may belong to a queried pair. A phase and output are feasible for a subconfiguration if there is a raw assignment of that phase satisfying its clauses and giving the specified output.

Call phase $i$ essential if changing just $i$ changes feasibility at some fixed output value for at least one subconfiguration of $C$. The same incidence graph is used for all subconfigurations. Its left vertices are the pairs and its right vertices are the clauses of $C$. A pair and clause are adjacent when the clause mentions a raw bit from the pair.

**Theorem.** All essential phases have distinct incident clause representatives. In particular their number is at most $s$. This works with an arbitrary phase image and arbitrary multiplicities of raw lifts. The clause representatives do not depend on which subconfiguration shows that a coordinate is essential. [Lean certificate](HallPhaseSupport.lean)

If Hall's inequality fails, take a smallest nonempty deficient set $W$ of essential pairs. Omit the pair containing $q$ if it belongs to $W$, or omit any one pair otherwise. The remaining pairs satisfy Hall's inequality since every subset is strictly smaller than $W$. They match bijectively to the clauses incident to $W$, because there are fewer incident clauses than pairs in $W$.

Starting from any feasible raw witness, change the phases of $W$ as desired. In each matched pair, set the literal of its assigned clause to true and use the mate to obtain the desired phase. For the omitted pair use its free orientation to preserve $q$, if it contains that output. The clauses incident to $W$ are all satisfied by the matching and the others preserve their old values. This repairs any old subconfiguration at the same output value, contrary to essentiality.

If $C$ has full phase image and forces $q=f(p)$, the essential coordinates of $f$ are among those matched. Thus both its number of essential inputs and its algebraic degree over $\mathbb F_2$ are at most $s$. For example a snapshot forcing the conjunction of $d$ independent phase bits needs at least $d$ clauses, even with no width restriction. The [paired 2-CNF degree bound](ForcedFiberSelectors.md) instead counts the relevant free trees and can be stronger for that model.

## Several affine outputs

For each pair designate one raw coordinate $x_i$ as its orientation. Let the retained output be an affine vector of raw bits, with its known phase-linear term subtracted. It can then be written as
$$
y = sum_i a_i x_i + b ,
$$
where $a_i$ are vectors over the binary field and $b$ depends affinely on the unpaired raw variables. If both coordinates of a pair occur in the original output, substitution of the second coordinate as $x_i+p_i$ identifies the phase-linear term to subtract. A single observed bit can be the designated coordinate itself and needs no subtraction.

Let $E$ be the essential phase set for feasibility at a fixed value of this normalized output, across all subconfigurations as before. For $U$ contained in $E$, let $N(U)$ denote its incident clauses and $r(U)$ the dimension of the span of the vectors $a_i$ for $i$ in $U$. Every nonempty $U$ satisfies
$$
|N(U)| ge |U|-r(U)+1.
$$
In particular, if $E$ is nonempty, $|E| le s+r(E)-1$. If no output is observed this yields the usual strict $s-1$ scope bound.

Suppose a nonempty $U$ violates the inequality. Choose a nonempty subset $W$ maximizing the nonnegative score $|W|-r(W)-|N(W)|$ over subsets of $U$. Consider the dual of the column matroid on $W$. A set of used columns is independent in this dual exactly when the unused columns span all columns of $W$. Its rank on $T$ contained in $W$ is $|T|-r(W)+r(W\setminus T)$.

Use Rado's theorem on the clause families in $N(W)$ to seek a matching into this dual matroid. If it fails, some subfamily $J$ has more clauses than the dual rank of its set $T$ of incident pairs within $W$. No clause of $J$ touches $W\setminus T$. Consequently the score of $W\setminus T$ is at least
$$
|W|-|T|-r(W\setminus T)-|N(W)|+|J| > |W|-r(W)-|N(W)|,
$$
contradicting maximality. So a matching exists. [Rado's theorem in Schrijver, Section 41.1](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=3)

Use that matching to set one literal per matched pair and repair the desired phases. All incident clauses are now satisfied. The unmatched orientations of $W$ are unrestricted by these choices and their columns span all the columns of $W$. Choose them to cancel the change in the output vector from the matched pairs. This preserves feasibility at the old output for any rephasing of $W$, simultaneously for every subconfiguration. Essentiality rules out such a nonempty $W$.

The rank term is necessary. On $r$ pairs take the one clause consisting of the non-designated bits and observe all $r$ designated bits. At output zero every phase except zero is feasible. All $r$ phases are essential, attaining $s+r-1$ for $s=1$.

The binary Hall theorem above is checked in Lean. The extension to several outputs uses the text matroid argument. For the projection through an entire proof, the known unprotected space transfer, and the sharp isolated-step separation, see [IsolatedLossSpace.md](IsolatedLossSpace.md).
