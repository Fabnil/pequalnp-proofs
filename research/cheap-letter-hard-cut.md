# Small letter diagrams and hard addressed cuts

A single safe ordered graph per input length can have a linear-size
LSB-first OBDD for its full letter while every coherent cut requires
exponential DNNF size. This holds on three states with identities
allowed, and on four states with two nonidentity letters of rank
exactly three. The DNNF lower bound transfers along a direct
address restriction. Thus no order of the cut's variables gives a
polynomial OBDD for this family.

The order of the letter diagram matters. With chronological
MSB-first letter access, one can build a small forward cut even
when products drop rank. There is also a four-state construction
with cheap LSB-first letters whose forced cut readout can be any
coNP language.

## A width-three readout for a conjunction of local tests

Use the chain $0<1<2$, start $0$, and final forbidden state $2$.
There is one block for every binary input $x$, in numerical order.
A row $i$ is marked if its local condition fails. Inside the block
use the following sequence.

1. Apply $112$, setting the actual state to $1$.
2. Scan the rows using $002$ at a mark and identity $012$
   elsewhere. Probe state $1$ at the end of this scan.
3. Scan the rows using $022$ at a mark and identity elsewhere.
   Apply $002$ at the end of the block.

If no row is marked, the actual trajectory reaches the probe and
then resets to $0$. If a row is marked, the actual trajectory is
already $0$, and the hypothetical probe state $1$ goes to $2$.
Both $0$ and $2$ have those same output states at every block
boundary. The graph is safe, and every coherent cut at each probe
therefore reads whether all local conditions at $x$ hold.

Let the number of rows be $M=2^b$, padding with unmarked rows.
Use an address with low $b$ row bits, then two phase bits, then
the $n$ instance bits. Phase $00$ applies the first letter only
at row zero. Phases $01$ and $10$ run the two scans. Phase
$11$ applies the final reset only at row zero. Unused steps are
identities. The horizon is $2^{n+2+b}$ transitions. Allow one
high bit for its terminal layer. The midpoint restriction sets the
row to zero, the phase to $10$, and the high bit to zero. Its
only varying bits are the $n$ bits of $x$.

Take an $n$-variable monotone 2-CNF from the bounded-degree
expander family of Bova, Capelli, Mengel and Slivovsky. For each
edge $\{u_i,v_i\}$, mark its row exactly when $x_{u_i}=x_{v_i}=0$.
Its Boolean function has DNNF size $2^{\Omega(n)}$, since it
has $\Theta(n)$ clauses and occurrences.
[Bova et al., Theorem 5](https://arxiv.org/pdf/1411.1995v3#page=10)

The multivalued OBDD for the full letter reads the row and phase
first, in the LSB-first address order. The initial tree costs
$O(M)$ nodes. For each selected row it queries only up to two
known positions among the remaining instance bits, in their
common order, then returns the table. The optional high bit is
tested at the end, with a fixed letter at invalid or terminal
addresses. The node count is $O(M)=O(n)$. A letter output is a
constant-size truth-table code, so one may equivalently use a
constant number of Boolean diagrams. Conditioning any cut DNNF
at the midpoint projection gives the expander formula. This also
proves the lower bound for all OBDDs, since they embed into DNNFs
with linear overhead.

The letters here have ranks two and three. Every nonempty
interval has product rank at least two, since a collision would
merge the two entire boundary trajectories. The whole product
has rank two.

## Two rank-three letters with the same gap

Use the [four-state binary replay tables](ordered-dense-rank.md)
$a=0013$ and $b=1233$. The boundary chain is $0<1<3$.
The words $baba,abba,aaaa,bbaa$ act there as the identity,
initialization, safe reset and rejection, respectively. Replace
each step of the three-state construction by its four-letter word.
Both physical letters have rank three. The whole product has
rank two and every interval product has rank at least two.
The four-step words can be indexed by two extra low bits, so
the letter OBDD size only grows by a constant factor. The probe
projection sets those low bits to zero. This gives the same
unconditional DNNF lower bound with no identity letter and no
variation in the ranks of individual letters.

## Nested local checking on four states

Let $V_n(x,y)$ be a bounded-fan-in polynomial-size verifier for an
NP language. Use a row index $u$ specifying the witness $y$ and
the Boolean value of every verifier gate. The $i$-th local
condition checks one gate equation or the output constraint.
It depends on a fixed bounded number of bits of $x$ and $u$
once $i$ is given. The input $x$ has an accepting witness
exactly when some row $u$ passes every check.

Use states $0<1<2<3$, start $0$ and final forbidden $3$.
The forward scan begins with $1123$. In each candidate row
$u$, reset with $0113$, apply $0223$ for each failing local
condition and identity for each passing one, then apply $0013$.
State $0$ is absorbing during the scan and records success on
an earlier candidate. On a fresh candidate state $1$ means
valid, state $2$ means invalid, and $0013$ maps the valid
state to $0$, the invalid state back to $1$. Probe state $1$
at the midpoint. It is actually reached exactly when no candidate
passes all its checks.

After the midpoint, scan the same rows with the opposite
validity encoding. For each row apply $0223$, then $0113$
for each failure with identity for each pass, and $0133$
at its end. The accumulator sends hypothetical probe state
$1$ to absorbing $3$ exactly when some candidate passes
every check. The actual state $0$ stays at $0$ throughout
this half. A final $0013$ sends the no-witness case from
$1$ to $0$. Every instance block returns the actual start
to $0$ and fixes $3$, so every cut gives the coNP answer.
The full product is rank two: the first row reset brings
states $0,1,2$ together after the initial letter, and the two
endpoint trajectories remain distinct. Raw letters are
identities and rank-three nondecreasing tables.

For explicit binary indexing, from low to high use a padded
check index $i$, two within-candidate phase bits, a $p$-bit
candidate index $u$, two outer phase bits, and the bits of $x$.
An extra high bit is allowed for the terminal layer. The within
phase bits select reset, tests, commit, and spare positions.
The outer phase bits select initialization, forward scan, reverse
scan, and final reset. Initialization and final reset occur at
the all-zero lower address in their outer phase. The probe is
the beginning of the reverse scan. Thus the restriction fixes
every field except the instance bits and uses state $1$.

For each check index and within phase, the letter diagram needs
only a bounded number of selected $u$ bits and $x$ bits.
Read the selected $u$ bits, then the outer phase, then the
selected $x$ bits in LSB-first order. The outer phase determines
the table to use in each case. A single branch for the zero check
index and first within phase needs an $O(p)$ all-zero test on
$u$ to recognize initialization and final reset. With $M$
padded local checks the complete letter diagram costs $O(M+p)$
nodes, allowing skips. The construction is uniform for any
uniform verifier family.

If every graph in this class admits some polynomial-size ordinary circuit cut, then
$\mathsf{NP}\subseteq\mathsf{P/poly}$. Uniform polynomial-time
synthesis would imply $\mathsf P=\mathsf{NP}$. For an unconditional
formula claim, take the verifier of a correct trace with output
zero for Andreev's function. It has $M,p=O(n)$. Its unique
correct trace qualifies exactly on negative inputs, so the cut
reads the original function. Tal's lower bound gives
$\Omega(n^3/(\log^2 n\log\log n))$ De Morgan leaves for every cut,
with $O(n)$ letter OBDD nodes and $O(n)$ address bits.
[Tal, Shrinkage of De Morgan Formulae from Quantum Query Complexity](https://eccc.weizmann.ac.il/report/2014/048/)

## Where the separation stops

A chronological MSB-first letter OBDD labels a dyadic tree of numeric
address intervals. Precompute the transition product for each node's
remaining interval. A prefix query follows the address and at each
right branch applies the complete left block to the actual state.
The OBDD need only carry that state and the current node. Completing
skipped levels adds at most a factor linear in the address length.
This yields a polynomial-size same-order forward cut with a singleton
start. No constant-rank assumption is needed.

There is also a width-sensitive upper bound for a leveled
LSB-first letter OBDD. Let its level state sets be $Q_k$ of size
at most $d$, with transition $T_{k,b}:Q_k\to Q_{k+1}$. For any
response function $F:Q_k\to\Sigma$ into the letter alphabet,
let $P_k(F)$ be the ordered product over all assignments of the
low $k$ bits, with each assignment's ending state interpreted by
$F$. These products satisfy
$$
P_{k+1}(F)=P_k(F\circ T_{k,1})\circ P_k(F\circ T_{k,0}).
$$
There are at most $|\Sigma|^d$ responses per level. An MSB-first
query carries the response from the high bits already fixed
and the actual physical state. On a high-bit one, apply the
summarized left product and then update the response by the
chosen transition. On zero only update the response. This gives
an MSB-first forward cut of size $O(a m|\Sigma|^d)$ for $m$
physical states. At fixed width and alphabet, logarithmic
letter OBDD width therefore suffices for polynomial cuts, and
an exponential MSB-first lower bound requires $d=\Omega(a)$.

On width two a nonidentity ordered letter is constant. Before the last
constant any suffix is already synchronized and safe. After it the
suffix is the identity. This gives a small cut with one threshold on
the address.

For width three with no identity letter there is a similar upper
bound in any address order. The nonterminal suffix ranks are one or
two and are nondecreasing in the layer. Rank-one suffixes accept
every state by safety. From the first rank-two suffix onwards, all
remaining letters have rank two and all consecutive transports
preserve ordinals. If the forbidden state is in the last image,
the backward cut tests the next letter's kernel ordinal against the
forbidden ordinal. If it is outside that image, every nonterminal
state is safe. Thus one hardwired address threshold and the given
letter OBDD produce a polynomial-size cut in the same order. An
address comparison to a fixed value in an arbitrary bit order can
remember the most significant differing position so far, taking
$O(a^2)$ nodes on $a$ address bits.

[CheapLetterCut.lean](CheapLetterCut.lean) checks both accumulator
passes on arbitrary lists of local check results. It also checks
safety at block boundaries, the exact rank-two block product and the
forced midpoint condition.
The address indexing, diagram bounds and lower-bound transfers are proved in the text.
