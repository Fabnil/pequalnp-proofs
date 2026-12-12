# Computational complexity of exact moment inversion

Consider the entire $N$-bit cube. A profile reader is an explicit
Boolean circuit with $N$ input wires and $N+1$ output wires. On a
mask $S$ of size at most $d$ it specifies a nonnegative integer
$$
 M_S=\sum_{x:S\subseteq\operatorname{supp}(x)}z(x).
$$
Include the empty mask. Use an explicit size parameter $1^N$.
The input length includes all circuits, the degree and any address.
A representative circuit takes the physical address $x$ and returns
the Boolean label $z(x)$. We allow a different circuit for each
instance. In particular, a representative may depend on every bit
of the reader. A class bound means that one polynomial and one
set of class parameters work for all instances. Size and any
input-dependent depth budget are measured against the full
description length, including the supplied circuits.

**Theorems.**

1. Given an address, reading the bit of the unique solution to
   these equations is EXP-complete under promise-preserving
   polynomial-time reductions, promised that the unique solution
   in the real box $[0,1]^{2^N}$ is Boolean. Equivalently the
   promised target is a strict degree-at-most-$d$ polynomial
   threshold function. The same result holds for a reader of
   exact degree-through-$d$ Chow parameters.
2. Deciding existence of a Boolean representative is NEXP-complete
   even with a circuit exhibiting a feasible half-integral table.
   The latter circuit outputs one of $0,1/2,1$ on each address.
3. For any one of the typical circuit classes
   $\mathcal C$ of Williams (including $\mathrm{P/poly}$),
   all Boolean-realizable instances of part 2 have polynomial-size
   $\mathcal C$ representatives iff
   $\mathrm{NEXP}\subseteq\mathcal C$.
   In particular, for each fixed depth $a$ and modulus $m\ge2$
   there is $\eta>0$ and there are infinitely many feasible
   instances from a polynomial-time generator on inputs $u$
   with polynomial-size readers and half-integral certificates
   in $N$, for which **every** Boolean representative needs
   more than $2^{N^\eta}$ gates at depth $a$ over
   AND, OR, NOT and $\mathrm{MOD}_m$.

The degree can be required to satisfy $d\le N^\gamma$ for
any fixed $\gamma>0$ in all three parts. The generator in
part 3 accepts an instance parameter $u$. Existence of infinitely
many hard parameters does not give an efficient way to find them.

The proof uses the [indexed tableau construction](IndexedMomentTableau.md).
Its crucial features are that the reader can aggregate over all
unpinned addresses in polynomial time, that the simulation works
over the real box for deterministic computations, and that specified
logical variables can be read at explicit physical addresses.

## 1. The deterministic problem and the promise

For finite real features $v_x\in\mathbb R^D$ and Boolean $z$,
the fiber of $\sum_x z(x)v_x$ in the real box is a singleton
iff there is a vector $c$ with
$(2z(x)-1)c\cdot v_x>0$ for every $x$. Indeed, if a second
table exists, the signed inequalities give a strictly positive
weighted sum for the difference of profiles. Conversely, a convex
combination of the signed vectors giving zero allows one to move
each label toward its opposite by the corresponding convex weight.
This gives a different feasible table. If no such combination
exists, separate zero strictly from the compact convex hull.
[BoxUniqueThreshold.lean](BoxUniqueThreshold.lean) proves both directions.
Use all multilinear monomials through degree $d$, including the
constant, for the stated equivalence. For the classical uniqueness
direction and robust variants see
[Diakonikolas and Kane](https://arxiv.org/abs/1811.03491).

For membership in EXP write down the linear system with $2^N$
variables, their box constraints and at most $2^N$ profile
equations. Append the constraint that the queried variable equals
one. Rational linear feasibility is polynomial in the explicit bit
length by [Khachiyan's theorem](https://people.orie.cornell.edu/miketodd/or630/lec_22.pdf).
The input to this algorithm has singly exponential size. Its answer
is correct on every promised input. The algorithm has no obligation
to recognize the promise.

For hardness choose any deterministic exponential-time decider.
Section 5 of the indexed construction produces a single reader
for all words $u$ of a given length and the address $e(u)$
of the final decision. The complete relaxed tableau, including all
disabled branches, is uniquely determined and integral. Only the
queried address depends on $u$. Thus even a polynomial-time compiler
returning small representative circuits on this promised family
would contradict the [deterministic time hierarchy](https://www.cl.cam.ac.uk/teaching/0607/Complexity/notes.pdf).
This argument does not rule out nonuniform circuits for the same family.

### A direct Chow reader

Use signed numerators
$$
 W_S=\sum_x (2z(x)-1)(-1)^{\sum_{i\in S}x_i}
$$
with an additional sign bit. The normalization by $2^N$ is fixed.
The monomials and characters through degree $d$ span the same
space, since each single-coordinate character is $1-2x_i$.
This justifies the promise equivalence and the LP upper bound.
A generic change of basis on a single query can take $2^d$
operations. The reduction needs a faster reader.

On a one-hot block, the character gives each symbol weight $-1$
if probed and $+1$ otherwise. Padding contributes $+1$ on
the supported rows. Let $\tau_v$ be the tag weights and
$w(y)$ the product of base weights. With $m(y)$, $C_v$
and $Z(v,y)$ as in the indexed construction, the character
sum for $z$ itself is
$$
 \tau_0\sum_y w(y)m(y)+
 \sum_{v\ne0}(\tau_v-\tau_0)\sum_{y\in C_v}w(y)Z(v,y).
$$
The first term uses exactly the clique inclusion-exclusion of
Section 4, multiplying each local count by the local character
weight. For the second term any nonzero prefactor implies a probe
in the tag block. Some base axis is therefore entirely unprobed.
On every compatible line in that axis the two labels sum to one
and the character weight is constant. Thus the inner sum is
$\frac12\sum_{y\in C_v}w(y)$, another product of local sums.
This works even if multiple symbols of a single block are probed.
Double the resulting integer and subtract $2^N$ for the empty
mask only, accounting for the $-1$ on the **entire** raw cube.
All computations have polynomial bit cost.

## 2. The integral problem with a supplied fractional solution

Fix a deterministic verifier $V(u,w)$ for a language in NEXP.
The witness has power-of-two length at most $2^{p(n)}$, where
$n=|u|$ and $p$ is polynomial. The verifier runs in time
$2^{\mathrm{poly}(n)}$. Allowing several such lengths is convenient.
Encode a choice of length exponent $\ell\le p(n)$ separately
and use the first $2^\ell$ positions of a padded witness tape.
Reject invalid length encodings.

Hardwire $u$ into the initial tape circuit in the space-time
construction. At time zero leave the witness and length bits free.
For example, use a local free bit at every tile, selected for just
the relevant initial tape cells. The remaining tape data are
initialized as before. Use a deterministic machine which reads
the chosen witness, stabilizes its answer at the origin and is
given sufficiently many time and tape cells. There is a local
predicate $A$ which is one except at the final origin tile,
where it requires the accepting output.

At **every** tile insert a local switch $b$ and a variable $s$
with the additional exact-one triple
$$
                 s+s+(1-b)=1.
$$
Use distinct occurrence copies linked to the same $s$.
For each computed state bit select zero if $b=1$, otherwise
use the original initialization or transition. Pin $b\lor A$
to one. Boolean solutions force $s=b=0$ separately at each
tile. Consequently a Boolean solution exists exactly when the
verifier accepts some witness, and **any** such solution supplies
a witness. Conversely every accepting computation extends to a
Boolean solution by the gate rules.

Now set all $b=1$, all $s=1/2$, and every free bit and every
state bit to zero. All ports reading states and their neighbours
are fixed by these states. All other gates, including the unused
initialization and transition logic, have integral inputs. Evaluate
them locally, extending equality links and complements exactly.
Only the copied half values and their complements need be fractional.
The signed tag rule produces entries in $\{0,1/2,1\}$ also at
tag zero because the prescribed line total is an integer. The table
has a polynomial-size evaluator constructed directly from the tile
logic. Evaluating the disabled transition uses known zero states
at the predecessor addresses. No run of $V$ is needed.

Every profile entry is an integer by the three reader rules,
including the halving on nonzero tags where a base axis is free.
The exhibited table guarantees the required ranges even for a
rejecting input. Thus no correction of a signed target is used
in this reduction. Conversely a nondeterministic exponential-time
machine can guess all Boolean labels, check all profile equations
and, if desired, check the furnished half-integral table by direct
enumeration. This proves part 2, even for the total language which
rejects invalid fractional certificates.

## 3. Witness circuit complexity

The initial witness track can be exposed by a very simple substitution.
Reserve an aligned power-of-two block of tape cells of length
$2^{p(n)}$. Give it a fixed higher binary prefix with last bit
zero. The lower $p(n)$ bits of the reflected Gray index are then
the Gray encoding of the offset within the block. Store the
witness in this Gray order. The verifier can read it in ordinary
order by permuting the tape in exponential time. Use a dedicated
track whose initial state contains a bit equal to the witness bit.
For a given solution hardwire the chosen $\ell$ and use only
the first $2^\ell$ positions **in witness order**.

With unpacked axes, querying that ordinary signal at time zero
amounts to constants, repeated address bits and their negations.
Indeed each desired bit of the logical Gray index is an input
bit or a constant. Each of its two one-hot copies with fixed
orientation has indicator wires $0,0,x_i,1-x_i$ up to permutation.
All other axes and the tag are constant. The two equal copies
contribute positive joint sign. At the remaining axes choose
allowed positive symbols. Thus any circuit for a Boolean solution
yields a witness circuit by a literal substitution. Allowing one
extra input layer for NOTs and a linear additive size overhead
covers conventions on negations. No access to the verifier,
the profile or a table of advice bits is required at query time.

Use [Williams, Natural proofs versus derandomization](https://people.csail.mit.edu/rrw/natural-journal.pdf),
Definitions 3.1–3.2 and Theorem 3.1. If
$\mathrm{NEXP}\subseteq\mathcal C$, apply the small-witness
theorem to the fixed exponential-time verifier checking the
explicit $2^N$-bit table against the input profile and certificate.
Reject witnesses of any other length.
This gives a polynomial-size representative on each yes instance.
Conversely, apply the assumed representative bound to the instances
above for each good verifier, and extract witnesses by substitution.
The input length and all circuit overheads are polynomial in $n$
for the fixed verifier. Williams's theorem gives
$\mathrm{NEXP}\subseteq\mathcal C$.

For the quantitative conclusion use Williams's Theorem 1.3 for
depth $a+1$ and modulus $m$, in the bad-input formulation in
the proof of Theorem 3.2. There is a fixed verifier with infinitely
many yes inputs of lengths $n$ for which each witness requires
more than $2^{n^\varepsilon}$ gates at that depth and modulus,
for some $\varepsilon>0$. Every Boolean representative circuit at depth
$a$ for one of the corresponding profiles must therefore have
size greater than $2^{n^\varepsilon}-O(N)$.
The reduction uses $n\le N\le n^K$ for some fixed $K$,
after padding as necessary. Taking $0<\eta<\varepsilon/K$
gives the claim for large lengths.

In every reduction one can fix extra coordinates to zero by
zero singleton moments to ensure $d\le N^\gamma$ with polynomial
padding. In the character version simply ignore padding probes
in the $z$-sum and use the new raw dimension for the constant
correction. The witness substitution appends zeros.

## 4. A uniform obstruction at logarithmic degree

For the Desk scale $d=\lceil\log_2 N\rceil$, one can still rule
out polynomial-time **uniform inversion** on a family of exact
readers of polynomial size in $N$. Here the reader can depend
on the particular input. The queried address can be fixed for
every input of a length.

Choose a deterministic language decidable in time
$2^{O(\log^2 n)}$ but outside P by the time hierarchy theorem.
Hardwire the $n$ input bits into the initial data circuit in the
deterministic tableau. Use just the time and position fields as
logical address, with $q=O(\log^2 n)$ bits in total. The local
template has polynomial size in $n$ including the initial data.
Implement the input lookup with identical wiring for each word
of a length, changing only the values of pinned constants.
The same output point then works throughout that length.

Apply both size improvements in the indexed construction with
chunk width $\lceil\log_2(n+2)\rceil$. Each pair of chunk axes
has polynomially many states, and the degree is $d_0=O(\log n)$.
The initial dimension $N_0$ is polynomial in $n$. To obtain
the precise degree convention without requesting any new
information, **first** add shared binary base axes if needed
until their total base-axis count $d$ satisfies
$2^d\ge N_0+2(d-d_0)$ and $2^d\ge n$. This still gives
$d=O(\log n)$. Each added axis has two opposite signs, as in
Section 2 of the construction. Now add zero padding to dimension
$N=2^d$. The reader thus covers every requested order through
exactly $\log_2 N$. The direct character reader works as well.

Polynomial-time evaluation of the designated bit on these
promised instances would decide the chosen language in P. The
same contradiction holds for a polynomial-time compiler that
outputs a representative circuit, since its output length and
evaluation time would be polynomial. The argument uses no lower
bound on the **existence** of nonuniform representatives.

## Scope

No result above rules out polynomial-size unrestricted circuits
for an explicit NP problem. Part 3 identifies the precise
unrestricted witness issue for this class of readers. The
EXP-completeness and witness lower bound need a larger degree
than the separate uniform obstruction in Section 4. The lower bound
for modular circuits does not refute an existential size budget
in the number of **explicit** moments.

In Lean, [OneHotLineMoments.matches_iff](OneHotLineMoments.lean)
checks the reduction to top-order line sums for consistent profiles
over nonnegative tables. The [tile lemmas](IndexedMomentTableau.lean)
verify the signed tag constraints, switch, port identities and
fractional multiplexer. The classification, address encoding and
quantitative reductions are text proofs. A separate
[weight example](FractionalMomentWeight.md) explains why even
efficiently readable exact moments can be extremely ill-conditioned.
