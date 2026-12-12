# Succinct exact moments encode unambiguous witness search

For an $N$-bit Boolean table $z$ and a set $S$ of its input
coordinates, write $M_S(z)=\sum_{x:\,S\subseteq\operatorname{supp}(x)} z(x)$. A succinct profile supplies each prescribed $M_S$ by a
circuit which receives $S$ as an $N$-bit mask. Its input is the
description of the circuit, the address length $N$, and the
degree bound $d$.

**Theorem.** Let $R(u,w)$ be a Boolean circuit, with $n$ input
bits $u$ and $m$ witness bits $w$, with $n+m\ge1$.
In polynomial time construct
a succinct order-$d$ profile, where
$$
  d=O\left(1+\frac{n+m}{\log(n+m+2)}\right),
  \qquad
  N\le O\big((n+m+1)(d+1)\big).
$$
Every specified moment is an in-range nonnegative integer. The
profile is realizable exactly when every $u$ has at most one
accepting witness. If it is realizable, its Boolean representative
is unique. There is a polynomial-size address encoder $e$ such
that the representative at $e(u)$ equals $\exists w\ R(u,w)$.

The reader for a profile built this way evaluates $R$ on at most
one pair $(u,w)$ per moment query. Its size is polynomial in the
address length and the size of $R$. It uses no counts or
existential queries of $R$.

## Blocks and the signed lift

Split both logical strings into chunks of at most
$k=\max(1,\lceil\log_2(n+m+1)\rceil)$ bits. A chunk with $L$
possible symbols contributes either $2L$ raw coordinates, for
input, or $L$, for witness. An input block has exactly one one,
at a coordinate $(a,t)$ with symbol $a$ and orientation
$t\in\{0,1\}$. A witness block has at most one one. It is empty
or has a one at a symbol coordinate. Let $V$ be the set of such
addresses, let $b$ be the number of blocks and set
$d=\max(2,b)$. Every address in $V$ has weight at most $b$.

An address $x\in V$ specifies input $u(x)$ and a partial
witness: an occupied witness block fixes its chunk and an empty
block supplies no restriction. Write
$$
 \sigma(x)=(-1)^{\sum_i t_i+\#\{\text{occupied witness blocks}\}},
 \qquad
 a_R(x)=\#\{w:R(u(x),w)=1,\ w\text{ extends that partial witness}\}.
$$
The signed integer table on the whole cube is
$$
 Z_R(x)=
 \begin{cases}
   (1-\sigma(x))/2+\sigma(x)a_R(x), & x\in V,\\
   0, & x\notin V .
 \end{cases}
\tag{1}
$$
When $\sigma=1$, the label is $a_R$. When $\sigma=-1$, it
is $1-a_R$. If $R$ is globally unambiguous the table is Boolean.
For any $u$, the address $e(u)$ uses orientations zero and
empty witness blocks. Its value is the number of $u$'s
accepting witnesses. A collision between two witnesses at one
input therefore makes (1) non-Boolean.

## Reading every moment in polynomial time

Write $Z_R=z_0+h$ with $z_0=(1-\sigma)/2$ on $V$. A query
with two coordinates from a block is identically zero on $V$.
Otherwise its restrictions are independent local probes. For
each block count the number $c_i$ of allowed local states
satisfying the probe and their signed sum $s_i$, using the
orientation sign from (1). Then
$$
 M_S(z_0)=\tfrac12\left(\prod_i c_i-\prod_i s_i\right).
$$
The local states are explicit and the integers have at most
$N+1$ bits.

For one accepted pair $(u,w)$, its contribution to $h$ is
a tensor product of two-point differences. At an input block,
the two states are the two orientations of its symbol. At a
witness block, they are the empty state and the occupied state
of its symbol. In both cases the first state has sign $+1$
and the second has sign $-1$. If the query omits any block,
the corresponding two-point signed sum vanishes, so this
query gives $M_S(h)=0$. If it uses one coordinate in every
block, it selects just one input, one witness, and one
orientation vector. Its contribution is $\sigma(x)R(u,w)$
for that single face address $x$.

For incomplete queries the target is consequently always a
baseline count. Every complete query selects a single valid
address and may flip its baseline bit. This also proves that
all targets are nonnegative and individually feasible when
$R$ is ambiguous.
[Lean factorization and cancellation](UnambiguousMomentProfiles.lean)

## Support and uniqueness

All specified two-coordinate moments within a block are zero.
For any Boolean representative, each positive row therefore
has at most one coordinate from that block. On every input
block, the sum of its singleton moments equals the total
number of positive rows, as it does for $Z_R$. Thus every
positive row uses exactly one input coordinate per input
block. All Boolean representatives are supported on $V$.

For arbitrary arithmetic tables on $V$, order-$d$ moments
are injective. Suppose two tables differ at a support $T$
of maximum cardinality among their disagreements. The
moment for $S=T$ has order $|T|\le d$. Within that sum,
every strict superset agrees, so the difference is exactly
the disagreement at $T$. This contradicts the specified
moment. Applying injectivity to a putative Boolean
representative and $Z_R$ gives both uniqueness and the
reachability equivalence.
[Lean injectivity and collision criterion](UnambiguousMomentProfiles.lean)

## Complexity consequences

1. **Reachability in this generator format is coNP-complete.**
   The format supplies $R$ and the fixed reader construction.
   Two different witnesses for a common input certify
   nonreachability. For hardness, let $R$ ignore its input,
   accept when a given SAT formula accepts the witness, and
   add one unrestricted dummy witness bit. A satisfiable
   formula yields at least two witnesses. An unsatisfiable
   formula yields none. The containment argument applies to
   this generator format.

2. **Existence of small representatives in the unambiguous
   format is exactly the $\mathrm{UP}$ circuit question.**
   For each language in $\mathrm{UP}$, apply the construction
   at each input length to its fixed polynomial-time verifier.
   A polynomial-size representative gives a polynomial-size
   circuit for that language by fixing the orientation and
   witness blocks as in $e$. Conversely, suppose
   $\mathrm{UP}\subseteq\mathrm{P/poly}$. For any fixed such
   verifier, asking whether a supplied input and partial
   witness admit an accepted extension is again a
   $\mathrm{UP}$ language, since there is at most one
   extension. A circuit for this language, a circuit for
   validity, and the parity in (1) give polynomial-size
   representatives. The equivalence concerns families from
   a fixed uniform verifier. It does not classify all
   succinct profiles.

3. **A polynomial-time compiler on all promised reachable
   profiles in the format would give $\mathrm{NP}=\mathrm{RP}$.**
   For a formula with zero or one solution, ignore the logical
   input in $R$, construct the profile, compile, and evaluate
   at a designated address. This distinguishes zero from one.
   Apply Valiant–Vazirani isolation to arbitrary SAT. An
   unsatisfiable instance always gives a reachable zero-witness
   profile and hence rejection. For satisfiable instances
   successful isolation gives a reachable one-witness profile
   and acceptance. Any behavior on ambiguous profiles can be
   truncated at the compiler's polynomial time bound. Under
   $P=NP$, a compiler in this format follows by building a
   circuit for the polynomial-time test for the existence of
   an accepting extension.
   [Valiant and Vazirani, NP is as easy as detecting unique solutions](https://ics.uci.edu/~vazirani/ValVaz.pdf)

4. **A moment-value oracle cannot implement this compiler
   efficiently, even on profiles with tiny representatives.**
   Fix a single logical input and compare the zero-witness
   predicate with a predicate accepting just one of the
   $2^m$ witnesses $w$. Every query with a nonzero
   difference determines a single candidate witness from
   its block coordinates. For a deterministic algorithm, the
   queries on the zero instance can rule out at most one
   witness per query. For a randomized algorithm, couple
   its execution on zero with its execution on a uniform
   hidden singleton using the same coins. The transcripts
   agree unless a tested witness is the hidden one, whose
   probability is at most $Q/2^m$ after $Q$ queries.
   Thus constant error below $1/2$ requires
   $\Omega(2^m)$ queries. Nonetheless both representatives
   have small circuits when their corresponding zero or
   singleton verifier is given as source code. This lower
   bound concerns moment access only.

The regular-basis lower bound for random exact profiles proves
exponential circuit complexity for many highly implicit
targets. Here the targets are efficiently readable, and the
representative complexity on the family identifies a specific
open circuit-class inclusion. The degree reduction uses the
empty state shared by all witness symbols. A one-hot encoding
with no empty state would expose witness subcounts on incomplete
queries and would not give the claimed reader.

Lean checks the finite tensor sum, the vanishing at an omitted
block, injectivity of restricted moments, and the exact
Boolean-versus-collision condition of (1). The encoding,
complexity reductions and oracle lower bound are text proofs.
[Related regular-basis lower bound](https://github.com/Fabnil/pequalnp-proofs/blob/a076c4b58b7b2c3dc92bd7a00d953994f2f700ed/research/RegularBasisFourier.md)


## Parity moments on the explicit block domain

Use the same set $V$, but sum only over $V$ and prescribe
the moments modulo two. Drop the baseline in (1) and let the
label be $a_R(x)\bmod2$. This is Boolean for every $R$, with
no unambiguity premise. The signs of the tensor pulse reduce
to one in $\mathbb Z/2\mathbb Z$. Omitting any block still
cancels its two states, and a query taking one coordinate from
each block returns $R(u,w)$ modulo two for the unique selected
pair. Two coordinates from a block give zero.

The truncated moments on $V$ are injective over
$\mathbb Z/2\mathbb Z$, so this parity label is the unique
Boolean representative on that domain. Its value at $e(u)$
is the parity of the accepting witnesses. It follows that the
existence of polynomial-size representatives for all these
uniformly generated profile families is equivalent to
$\oplus P\subseteq P/\mathrm{poly}$. The reverse direction
uses the $\oplus P$ predicate for the parity of accepting
extensions to a supplied partial witness. A uniform
polynomial-time compiler would give $P=\oplus P$, and this
equality would supply a compiler by constructing a parity
predicate circuit with the supplied $R$ hardwired.

The domain restriction matters. On the full cube, modular
degree-two zeros do not force vanishing outside $V$. For
any $d<N$ the $D=\sum_{j\le d}\binom Nj<2^N$ modular
moments define a linear map on $2^N$ binary labels, so
every nonempty fibre contains at least $2^{2^N-D}$
Boolean tables. Full-cube uniqueness in the integer
construction instead uses nonnegative counts to enforce
support.

The Lean proofs of the tensor identity and injectivity are
generic in the coefficient ring and apply to
$\mathbb Z/2\mathbb Z$. The complexity equivalences and
full-cube dimension count are proved in the text.
