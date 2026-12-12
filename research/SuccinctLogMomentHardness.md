# A parsimonious lift to logarithmic-order Boolean moments

The order-$d$ profile of a Boolean table on $n$ bits records
$\sum_x z(x)\prod_{i\in S}x_i$ for all $|S|\le d$.
For $d=\lceil\log_2 n\rceil$, reachability from a succinct specification
is NP-hard. It is NP-complete when the pair margins are supplied
explicitly and the full profile is accessed by the generator below.
Its profile fibre
is in bijection with the $0/1$ three-way tables with prescribed pair
margins. Every representative on these instances has a circuit of
size $O(n+abc)$, where $a,b,c$ are the three dimensions.

## Exact lift and its inverse

Use three one-hot blocks with $a,b,c$ coordinates, $r=d-2$ carrier
bits and padding bits forced to zero. Take $n$ a power of two in
$[2(a+b+c)+8,\,4(a+b+c)+16)$ so the coordinates fit. An allowed
address has exactly one one in each block and hence specifies a
triple $u\in[a]\times[b]\times[c]$ and a carrier $y\in\{0,1\}^r$.
This domain is the zero set of the nonnegative degree-two
polynomial obtained by squaring each difference between a block
weight and one, summing the three squares and adding the padding bits.

A query including padding or multiple coordinates from a block has
target zero. Otherwise write it as $(P,Q)$, where $P$ pins the
selected blocks to their indicated elements and $Q$ selects some
carrier bits. Let $b_P$ be the number of triples compatible with $P$.
For at most two selected blocks, let $m_P$ be the specified pair
margin or its implied singleton margin or total. Require consistency
for these lower margins. If $Q$ is a proper subset of $[r]$, set
the target to $b_P2^{r-|Q|-1}$. If $Q=[r]$, the order bound
gives $|P|\le2$. Set the target to $m_P$ when $r$ is even and to
$b_P-m_P$ when $r$ is odd. All queries can be answered in polynomial
time from the given margins.

A feasible table $h$ lifts to $z(u,y)=h(u)\oplus\operatorname{parity}(y)$
on allowed addresses, with zero elsewhere. Whenever a carrier bit
is free, exactly half the carrier choices give one for each triple.
When all carriers are fixed to one, the slice is $h$ or its
complement according to the parity of $r$. This gives all the
specified moments.

Conversely, singleton counts force all positive rows to have zero
padding. Pair counts force at most one active bit in each block.
The singleton counts for the block sum to the total count, forcing
exactly one there in each positive row. Now fix a triple and an
edge of the carrier cube. Its label sum is the sum of the table against the product of the
three active indicators and the $r-1$ pinned carrier literals. Expand the
negative literals. Each monomial has order at most
$3+r-1=d$ and its carrier set is proper. Those moments equal
the moments of the alternating parity table on this triple,
so the edge has exactly one positive endpoint. The resulting
labeling is determined by the value at zero and must alternate
by carrier parity. The all-one carrier pair moments then recover
the input margins of the slice $h$ at zero. These two maps are
inverse. For $r=0$ the original pair constraints alone give
the one-hot construction.
[Lean edge-to-global uniqueness](LogMomentParityLift.lean)

A circuit checks one-hot blocks and padding by linear-size scans,
computes $h$ with at most $abc$ three-input conjunctions and an OR,
and adds carrier parity. Two different tables disagree on exactly
$2^r$ times their original number of disagreements after the lift,
since complementing both bits does not change equality.

## Uniform complexity

Completing a partial Latin square is NP-complete. Use a complete
tripartite graph on rows, columns and symbols. For every given entry
remove its three incident pair edges. The pair margins are the
remaining edge indicators. A feasible $0/1$ table partitions the
remaining edges into triangles and so extends the square.
[Colbourn's theorem](https://doi.org/10.1016/0166-218X(84)90075-1)

A candidate three-way table has polynomial length and its margins
are polynomial-time checkable. The lift therefore gives
NP-completeness in this succinct format and exactly preserves the
number of witnesses. A polynomial-time procedure that receives
the target-count evaluator and outputs a circuit realizing the
profile on all reachable inputs would imply $P=NP$. Run it up
to its polynomial time bound, evaluate the answer at the
zero-carrier addresses and check the three-way table. On a no
instance there is no such table irrespective of the circuit it
returns. For a procedure receiving the explicit list of all
moments, the same reduction only gives $NP\subseteq\mathsf{QP}$,
since the list has quasipolynomial length.

The NP-hardness of Latin-square completion is from the literature.
The support enforcement, parity lift, bijection and complexity
bounds are proved in this note. Lean checks complementarity and
uniqueness across the carrier cube.
