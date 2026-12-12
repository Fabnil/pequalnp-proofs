# Three idempotent letters suffice for circuit computation in addressed cuts

For every bounded-fan-in Boolean circuit $C$ of size $s$, counting
its input nodes, there is a fixed straight-line grammar of
$O(s\log(s+2))$ productions over the three monotone idempotents
$011,022,002$ on the chain $0<1<2$. Its expansion is a safe
transition word with start $1$, final forbidden state $0$, and rank
two for every nonempty contiguous product. The layer count is a power
of two, with $O(s)$ address bits. One read-once projection from the
variables of $C$ to these address bits gives $C$ at state $1$ in
**every** coherent cut. Each variable occupies exactly one address bit,
and the graph description is fixed across all assignments.

For any word in this model over at most two idempotent letters, **some**
cut has an $O(a+1)$-size OBDD on the $a$-bit address and the fixed-size
state input. For polynomial-size grammar families, the functions
that can be forced on a read-once projected address domain form
exactly $\mathsf{P/poly}$. The assertion that every safe grammar
in the class admits a coherent cut of polynomial De Morgan formula
size is equivalent to $\mathsf{P/poly}=\mathsf{NC}^1$, with
nonuniform $\mathsf{NC}^1$.

## The address stores the initial values

Use AND, OR and NOT, with fan-in at most two, and give each input
variable a single source shared by all its uses. Append a NOT gate to
the output of $C$ and number the $n=O(s)$ nodes in reverse topological
order $n,\ldots,1$, with the new output at $1$. Its value goes to a
separate terminal register $0$. Write $e_{ij}$ for the number of
wires from node $i$ to $j<i$, including the new terminal wire.
Define
$$
A_i=16^i,\qquad B_i=\sum_{j<i}A_j=\frac{A_i-1}{15},\qquad
S_i=\sum_{j<i}e_{ij}A_j.
$$
Each gate has fan-in at most two, so $S_i\le 2B_i$.
Start each source register at its input bit or constant, each NOT
register at $1$, and all other registers at $0$. If $c_i(x)$
is that initial content, set
$$
T(x)=\sum_{i=1}^n c_i(x)A_i.
$$
The only address bits depending on $x$ are the bits $4i$ of the
variable-source registers. The base-16 digits of $T$ are zero or one,
so this uses each original variable exactly once.

For each node construct two weights $H_i,L_i$.

| Kind | $H_i$ | $L_i$ |
| --- | --- | --- |
| AND | $2A_i-S_i$ | $A_i$ |
| OR or source | $2A_i-S_i$ | $A_i-S_i$ |
| NOT with baseline one | $2A_i$ | $A_i-S_i$ |

Process the weights $H_n,L_n,\ldots,H_1,L_1$. At each step subtract
the weight if the current integer is at least that weight.

Before node $i$, the integer is $dA_i+R$, with the remaining
registers encoded in $R$. For every unprocessed register, its current
count plus the number of incoming wires still awaiting processing is
at most two. This holds at initialization, including the NOT baseline.
Sending at most one unit along each outgoing wire preserves this
inequality. Hence $d\le2$, $R\le2B_i$, and
$R+2S_i\le 6B_i<A_i$.

When $d=2$, the high weight is selected. The residual afterward is
at most $R+S_i<A_i-S_i$, so the low weight is skipped. When $d=1$,
the high weight is skipped and the low weight is selected. At $d=0$
neither is selected. The current digit is cleared in every case.
The residual gains $S_i$ precisely when the node's Boolean output
is one. For a NOT gate, this is the case $d=1$, where the incoming
bit is zero. The wire bound ensures that these additions produce no
carries between registers. Induction gives final residual $\neg C(x)$.

The weights are superincreasing when listed in increasing processing
digit. The total $P_i$ of weights below $i$ is at most $3B_i$,
and both $L_i$ and $H_i-L_i$ are at least $A_i-S_i>P_i$.
With strictly superincreasing weights, a target at least the largest
remaining weight must use it if the target is a subset sum. A smaller
target cannot use it. Induction therefore identifies subset-sum
membership with a zero greedy residual.

## A compressed word with an exact address range

Let $P$ be the sum of all gate weights. Add the largest weight
$$
w_*=16^{n+1}-1-P .
$$
We have $w_*\ge12 B_{n+1}>P,T(x)$. The extra weight is skipped
by all projected addresses, and the new weight sum plus one is
$16^{n+1}=2^{4(n+1)}$.

Starting with the one-letter word $W=1$, for each weight $w$
in increasing order replace $W$ by $W\,0^{w-|W|}\,W$.
The second copy starts at $w$, so the one positions are exactly
the subset sums with zero-based indexing. The expansion begins and
ends in one and has length $16^{n+1}$. Its bit at $T(x)$ equals
$C(x)$. No arithmetic on the projected query is needed.

Each weight and gap has $O(n)$ bits. Using shared zero runs of
length $2^j$ gives a direct $O(n^2)$-production grammar. To
obtain $O(n\log(n+2))$, write $L_i=A_i-u_i$ and
$H_i=2A_i-v_i$, where $u_i,v_i$ are each $0$ or $S_i$.
Put $D_i=A_i-P_i-1$. The gap lengths of the pair are
$D_i-u_i$ and $D_i+u_i-v_i$, each of which is $D_i$,
$D_i+S_i$, or $D_i-S_i$. Share the words $0^{D_i}$ via
$$
D_1=15,\qquad D_{i+1}=D_i+12A_i+u_i+v_i.
$$
Use one reference to $0^{A_j}$ per outgoing wire to create each
$0^{S_i}$. The total number of wires is $O(n)$.

The case $i=1$ of $D_i-S_i$ has constant size. For $i>1$, use
$$
D_i-S_i=D_{i-1}+u_{i-1}+v_{i-1}+(12A_{i-1}-S_i).
$$
Here $S_i\le 2B_i<3A_{i-1}$. The bracket has
$O(1+\operatorname{outdeg}(i))$ constant-digit intervals in base
sixteen. Away from the nonzero digits of $S_i$ and the top digit,
subtraction gives a run of zeros or fifteens according to the borrow.

For each digit $c=1,\ldots,15$, precompute
$0^{c\sum_{j\in J}A_j}$ for each block $J$ in a binary segment
tree on the digit positions. The leaves use powers of two and
each parent concatenates its two children. There are $O(n)$ blocks
per digit. A constant-digit interval is a disjoint union of
$O(\log(n+2))$ blocks. This gives $O(n\log(n+2))$ total
productions for the brackets. The single largest padding run
uses another $O(n)$ through its binary expansion. Rule references
cost $O(\log(n+2))$ bits, giving $O(n\log^2(n+2))$ description bits.

The greedy simulation is related to Karloff and Ruzzo's circuit
reduction to superincreasing knapsack. Lifshits and Lohrey prove
uniform P-completeness of querying a binary SLP using the sparse
word construction. Here the grammar is fixed for the circuit,
and the additional structure is a read-once address projection,
the exact power-of-two padding, the grammar bound, and the
ordered-cut construction.
[Karloff–Ruzzo, The Iterated Mod Problem](https://doi.org/10.1016/0890-5401(89)90008-4)
· [Lifshits–Lohrey, Querying and Embedding Compressed Texts](https://logic.pdmi.ras.ru/~yura/en/ll2006.pdf#page=3)

## Three letters force the bit

Use lower track $0$ always. At old layer $t$, the upper track has
state $1$ if $W[t]=1$ and state $2$ if $W[t]=0$. For each pair
of adjacent old layers, insert two letters:

- Use $011$ if $W[t]=1$, or $002$ if $W[t]=0$.
  This fixes both tracks. On a zero it also maps hypothetical
  state $1$ to lower track $0$.
- Use $011$ if $W[t+1]=1$, or $022$ if $W[t+1]=0$.
  This sets the upper track for the next old layer.

Append one terminal $011$, which fixes both tracks since $W$ ends
in one. The run starts in state $1$ and ends in state $1$.
Both tracks stay distinct throughout, and every letter has rank
two, so every nonempty contiguous product has rank two. The new
layer count is $2|W|$. The new probe is layer $2T(x)$ with
state $1$, appending one constant zero bit to the address.

If $W[T(x)]=1$, the probe is reached. If $W[T(x)]=0$, the
next letter takes the probe to track $0$, which remains at
the forbidden state. Every coherent cut therefore gives the bit.
At each bit-grammar concatenation one joins its child transition
words with two boundary letters obtained from their first and
last bits. This changes the grammar size by a constant factor.

## Two idempotent letters admit a linear OBDD cut

The complete list of monotone rank-two idempotents on three states is
$011,022,002,112$. The six distinct pairs have the following cases.

- $011,022$ and $002,112$ share a kernel. Each idempotent
  preserves both kernel classes. At every nonfinal layer include
  the class containing the start. At the final layer include only
  the actual terminal state. The last letter maps the whole
  chosen class to that state, which is safe.
- $022,002$ share their image and fix each point in it. After the
  first step the actual state is constant. The forward singleton
  cut depends only on whether the address is zero.
- The other pairs allow at most one switch. Both switches between
  $011$ and $112$ have rank one. For $011,002$, the switch
  from $011$ to $002$ has rank one. For $112,022$, the
  switch from $112$ to $022$ has rank one. An admissible
  word has at most two constant stretches. Its forward singleton
  cut only needs the first step and the switch address.

One letter gives the same singleton argument, and an empty word
only needs to include the safe start. Address comparisons use
$O(a+1)$ OBDD nodes in most-significant-bit order. Each state
test has constant size.

This is an existence bound for a cut. For example, with start $0$
and final forbidden state $2$, the pair $002,022$ admits the
constant cut $\{0\}$. The canonical backward label at state $1$
tests whether the first letter of the suffix is $002$ and can
encode unrestricted grammar random access.

## Complexity consequences and verification

An ordinary polynomial-size backward cut is available for any fixed
grammar on fixed width. Precompute the expansion length and
transition product of each production. Both have polynomial-size
descriptions. To evaluate a suffix at layer $t$, descend one
child at each concatenation. For a descent into the left child,
include the stored full product of the right child. For a descent
into the right child, subtract the left child's length from the
address. A finite table composition, comparison, subtraction, and
multiplexing at each level give the polynomial bound. The terminal
address uses the identity suffix. Test the resulting state against
the forbidden state.

At exact rank two, the first table of a nonempty suffix determines
the two kernel classes. Their images cannot merge. The last table's
image must be the final image, because both have two points.
Monotonicity orders the two correspondences. Thus one addressed
table lookup and the fixed final image suffice.

Projecting any formula for a cut gives a formula for $C$.
Conversely, if $\mathsf{P/poly}$ has polynomial De Morgan formulas,
apply that conversion to the polynomial ordinary cut just described.
This is a statement about circuit families and formula size.
Uniform evaluation with the grammar as input is a separate
P-complete problem under NC reductions. For the lower bound, pad the
binary input word with a leading $1$, a zero run and a final $1$
to reach a power-of-two length. A zero-based original query at
$t$ becomes probe address $2(t+1)$. Expansion lengths are
counts of paths to terminals in the acyclic grammar and are
computable by repeated squaring of its adjacency matrix with
polynomial-bit integers. The first and last bits can be obtained
by pointer doubling along the extreme child paths. This gives
an NC reduction from compressed binary querying. Suffix evaluation
gives membership in P.

For a concrete lower bound choose Andreev's function on $N$ bits.
It has $O(N)$ ordinary gates from the disjoint block parities and
a multiplexer tree. Tal's De Morgan bound therefore gives
$\Omega(N^3/(\log^2 N\log\log N))$ leaves for every cut in the
three-idempotent family, with $O(N)$ address bits and
$O(N\log(N+2))$ grammar productions.
[Avishay Tal, Shrinkage of De Morgan Formulae from Quantum Query Complexity](https://eccc.weizmann.ac.il/report/2014/048/)

## Counting accepted addresses

Consider the following promise problem. The input consists of a safe
grammar in this model, a state probe, and a subcube of the binary
addresses specified by fixing any subset of the coordinates.
Every address in the subcube has the same label in all coherent
cuts, although the label can vary with the address. Count the
addresses in the subcube whose common label is one.

With at most two letters this count is computable in polynomial
bit time. The two-letter proof constructs a cut described by at
most two fixed address thresholds and finite state tests. The
first and last letters and the total length are computed from
the grammar. In the one-switch case, mark each production whose
expansion contains the second letter. Descending to its first
occurrence and adding the lengths of skipped children finds
the switch in polynomial time. Counting addresses consistent
with a given address subcube in the resulting OBDD is a bottom-up
count, with powers of two for skipped free variables. By the
promise its answer is common to all cuts.

With the three fixed letters above, this problem is #P-complete
under parsimonious reductions. Apply the circuit construction to
the usual #CircuitSAT input. Its projected address domain is a
subcube, and each assignment appears at exactly one address because
each variable occupies a distinct coordinate. Both output values
are forced there. Thus the construction preserves the count.
Existence of an accepted address is NP-complete by the same
reduction, and finding one recovers a satisfying assignment.

For membership in #P, use the total extension that counts addresses
at which the state reached from the start equals the probe. On a
safe word the forward reachable singleton at each layer is a
coherent cut, so this count agrees with the promise problem.
An addressed prefix product is computable in polynomial time
by the same descent used for suffixes. One can reject invalid
length and safety inputs in polynomial time as well. Rank two
can be checked on letters and adjacent pairs. If each adjacent
product has rank two, each new letter is injective on the two-point
image of the previous letter, so all longer products retain rank
two. The set of adjacent pairs is computed bottom-up in the grammar.

The promise matters for the two-letter bound. Counting just the
forced-one addresses, with other addresses allowed to have free
labels, is #P-hard already for $011,022$. Replace each bit of the
compressed word by two copies of $011$ for a one and $022$ for a
zero. Use one copy at the final bit. Start at $1$, forbid $0$,
and query state $1$ at address $2T(x)+1$. The current letter has
just sent the upper class to state $1$ or $2$, according to the
bit. This preserves the assignment count, since exactly the
reachable probes are forced to one. The zero probes can be
included in the cut that keeps the whole upper class at each
nonfinal layer, so these inputs need not satisfy the promise.

[GreedyCircuitAddress.lean](GreedyCircuitAddress.lean) checks the
gate arithmetic, the carry budget, separation, simulation, padding,
the address as a sum of distinct binary place values, and
injectivity on bounded register digits.
[IdempotentCutAddresses.lean](IdempotentCutAddresses.lean) checks
the classification, forbidden adjacent pairs, three-letter rank
and forced label, and its composition with the register network.
Both use [SparseWordAddresses.lean](SparseWordAddresses.lean).
The bounded-fan-in circuit translation, grammar size accounting,
two-letter OBDD compiler, and complexity reductions are proved in text.
