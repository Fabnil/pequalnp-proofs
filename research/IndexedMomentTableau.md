# A uniquely realizable moment reader can encode an exponential-time computation

A Boolean table on addresses in $\{0,1\}^N$ has moments
$$
 M_S(z)=\sum_{x:S\subseteq\operatorname{supp}(x)}z(x).
$$
A succinct order-$d$ profile is specified by $N,d$ and a circuit
on $N$-bit masks returning these counts in binary for $|S|\le d$.
There is no input oracle for a satisfying table.

**Theorem.** For each fixed deterministic exponential-time machine
and each input length $n$, one can construct in time polynomial in
$n$ a succinct profile with $N=\operatorname{poly}(n)$ and a
unique representative $z_n$ even among tables with entries in
$[0,1]$. That representative is Boolean. A polynomial-time address
encoder $e_n$ satisfies
$$
 z_n(e_n(u))=1 \quad\Longleftrightarrow\quad
 \text{the machine accepts }u
 \qquad (u\in\{0,1\}^n).
$$
The reader and the profile are common to **all** inputs of a length.
In a more restricted construction for an NP verifier, the value at
a designated address is existence of an accepting witness, with
arbitrary witness multiplicity. Every table in this restricted
construction has a polynomial-size circuit if and only if
$\mathrm{NP}\subseteq\mathrm{P/poly}$, where the quantifier is
over families from fixed uniform polynomial-time verifiers.
Alternating existential and universal quantifiers gives the analogous
statement with PSPACE. The exponential-time family gives the analogous
statement with EXP.

In particular a polynomial-time compiler from succinct readers to
representative circuits, even promised uniqueness and restricted to
the exponential-time family, would give $P=\mathrm{EXP}$, contrary
to the deterministic time hierarchy. The existence of small
**nonuniform** representatives is a separate question.

## 1. Local equations on the Boolean cube

Fix an address $a\in\{0,1\}^q$. At each address put the same
polynomial-size list of Boolean variables and equations. A pin may
fix a variable to a constant or to one address bit. Other equations
say that exactly one of two or three listed variables equals one.
A designated set of port variables has the additional constraint
$$
 p(a)=p(a\oplus e_j)
$$
for one assigned axis $j$ per port. Auxiliary variables may differ
at different addresses. This description has size polynomial in
the number of variables, equations and $q$.

Usual gates have functional encodings. For each variable needing
a complement introduce a partner with the pair sum one. For
$z=x\lor y$ take four flags $h_{00},h_{01},h_{10},h_{11}$
with sum one. This constraint uses the two triples
$(h_{00},h_{01},t)$, $(h_{10},h_{11},\bar t)$.
Also require the triples
$(h_{10},h_{11},\bar x)$, $(h_{01},h_{11},\bar y)$
and the pair $(h_{00},z)$.
Exactly the flag for $(x,y)$ is one and all auxiliary values
are determined. Negation, copying, AND and multiplexing follow.
This also encodes circuits with shared subexpressions.

The relaxation to real variables in $[0,1]$ preserves gate
propagation on Boolean inputs. The flags are a probability
distribution with marginals $x,y$. A Boolean marginal concentrates
all mass on its prescribed side, so two Boolean marginals force
all flags. The split variable $t$ and its complement are also
determined. Even when one input to an OR is fractional, an
input equal to one forces output one. Dually, an input equal
to zero forces an AND output zero. Implement a multiplexer
with AND gates for each selected arm followed by OR. A zero
input to OR forces zero mass on both flags with that input
one, so the output is the other input, even if fractional.
By complementation, AND with a one also transmits the other
input. Thus the multiplexer with a Boolean control transmits
the selected value exactly even if both arms are fractional.

For any local variable $v$ and axis $j$, two ports
$p_{j,0},p_{j,1}$ specific to this variable and axis can read
the values of $v$ at either end of the $j$-edge. Impose locally
$v(a)=p_{j,a_j}(a)$ by a multiplexer. The port equations then
force
$$
 p_{j,b}(a)=v(a[j\leftarrow b]).
$$
The ports are uniquely determined by $v$. Different uses of the
same signal can share the same ports.

### Logical normal form

Use master variables for the local signals. For each occurrence in
a pair or triple equation introduce a fresh occurrence variable
and impose equality to the master by two pair equations through
a fresh complement variable. Retain pins on masters. For each
port master add a new vertex, called its bridge, and a pair
equation on that master and the bridge. The bridge value is
indexed by the address with bit $j$ **omitted**, and its meaning
is the complement of the common port value at the two endpoints.
This replaces the port equation bijectively.

Make a graph $H$ on the resulting variable names, including
bridges, joining variables sharing a pair or triple equation.
The occurrence cliques are disjoint and each complement
vertex in an occurrence link has just its two nonadjacent
neighbours, a master and an occurrence. A bridge is a leaf.
Consequently every clique has size at most three, each triangle
is one specified triple, and no specified pair is in a triangle.
All pins are on non-bridge names. Use one pin per pinned master,
creating separate pinned input wires if necessary.

## 2. One-hot blocks and local supports

The physical address consists of one-hot blocks. One block
is a tag with symbols $0$ and all vertices of $H$. The other
blocks, called base axes, have a common Cartesian product $Y$.
A point is denoted $(v,y)$ with tag $v$ and $y\in Y$.
Let $L$ be the number of base axes. We prescribe all moments
through degree $d=L$, so a query can specify at most all but
one block. There are at least three base axes, inserting constant
many binary axes if needed. All axes are explicitly represented
with one physical bit per symbol. The number $N$ of physical
bits is $O(q+|H|^2+1)$. Extra padding coordinates may be fixed to
zero by their singleton moments.

For each name $v$, a support $C_v\subseteq Y$ will be a
disjoint union of Cartesian products of two-symbol sets. Each
product corresponds to one address of that variable. Define
a sign on each alphabet. Let $s(y)$ be the product of these
signs. On each two-symbol set the signs must be opposite.

* For each data bit $j$ use two four-symbol axes
  $(a_j,t_j)$, $(a'_j,t'_j)$ with sign
  $(-1)^{a_j+t_j}$ and $(-1)^{a'_j+t'_j}$.
  Every ordinary name requires $a_j=a'_j$ and allows either
  orientation on each axis. That pair of axes has four states
  for each fixed logical bit. A bridge for $j$ instead requires
  $t_j=t'_j=0$ and lets $a_j,a'_j$ vary independently.
  It uses the ordinary rule at the other bits.
* For every nonedge $\{u,v\}$ in $H$, use an axis with
  symbols $A,B,C,D$ of respective signs $+,-,-,+$.
  On this axis $u$ allows $A,B$, $v$ allows $D,C$,
  and every other name allows $A,C$. Fix either order
  of the two endpoints of the nonedge.
* For each name $v$, give it a private axis permitting
  $A,B$ for itself and $A,C$ for all other names, with
  signs as above. This permits an address in $C_v$ which
  is in no other support.
* Add a shared binary axis $r$ of signs $+,-$, unrestricted
  for every name. Extra binary axes, if any, use the same rule.

For a fixed name and fixed values on all but one base axis,
there are either zero or exactly two compatible states on
the free axis, with opposite signs. The ordinary duplicated
logical bit is determined by its mate. In particular, the
two states always belong to one and the same product component
of $C_v$.

Write $J(y)=\{v:y\in C_v\}$. The nonedge axes ensure that
$J(y)$ is a clique. At a base point with a mismatch
$a_j\ne a'_j$, only a bridge for $j$ can be present. Two
bridges cannot be present together. Every nonsingleton $J(y)$
thus uses a single ordinary address and any bridge there has
the corresponding omitted-bit address.

Conversely, every equation clique can be exposed as $J(y)$
at every ordinary address. Set all duplicated logical bits to
that address with both orientations zero. A nonedge axis has
at most one endpoint in the clique. Choose $A$ if the first
endpoint is present, $C$ if the second is present, and $A$
otherwise. On private axes use $A$. No extra vertex can be
present because every equation clique is maximal. Singletons
can be exposed by the private symbol $B$, with other axes
chosen to meet that name's restrictions. All these choices
allow **either** value of $r$.

## 3. Prescribing the line sums

For a nonzero tag $v$, the intended label is zero outside
$C_v$. Inside, if the corresponding logical variable has
value $X_v$, set its label to
$$
 Z(v,y)=
 \begin{cases}
 X_v,&s(y)=+1,\\
 1-X_v,&s(y)=-1.
 \end{cases}
$$
Every line in a base direction at this tag has prescribed
sum half the number of compatible points, independently of
the logical variables. Conversely, once support is enforced,
these line sums force an alternating table on each
product of pairs. Starting at a point of positive sign,
changing one coordinate complements its value. Every point
of the product is reached this way, so one bit determines
the whole product. This gives exactly one unknown $X_v\in[0,1]$
per ordinary address or bridge address.

For the tag line at $y$ define its required total $m(y)$.
If $J(y)$ is empty use $m=0$. Otherwise put $K=|J(y)|$
and define a number $h$ as follows.

* For a singleton with a pin to $b$, take $h=2b$.
* When $J(y)$ is a specified pair or triple take $h=1+r$.
* In all other cases take $h=1$.

Use $m=h$ at positive sign and $m=K+1-h$ at negative
sign. The zero-tag label is determined by
$$
 Z(0,y)=m(y)-\sum_{v\ne0} Z(v,y).
$$
Writing $A=\sum_{v\in J(y)}X_v$, this label equals $h-A$
at positive sign and $1-(h-A)$ at negative sign. Thus its
membership in $[0,1]$ requires exactly $h-1\le A\le h$. At a full
equation clique both values of $r$ occur for the same
logical variables. The intersection of the two allowed sets
is $\{1\}$, including when the two signs differ. A pinned
singleton enforces its designated bit. Any pair which is a
proper subset of a triple only requires its sum to be at most
one, a consequence of the triple equation. An unpinned
singleton has no additional constraint. These observations
give both directions of the construction over $[0,1]$. If
the variables are Boolean then so are the zero-tag entries.

## 4. A polynomial-time reader for all moments

The reader inspects a physical bit mask. For incompatible
queries, including a double pin in any one-hot block, set the
answer to zero. Otherwise the base pins describe a subproduct
$P\subseteq Y$.

1. With no tag pinned return $\sum_{y\in P}m(y)$.
2. With a nonzero tag $v$ pinned return $|P\cap C_v|/2$.
   At least one base axis is free, so this is an integer by
   the two-state line property.
3. With tag zero pinned return
   $\sum_{y\in P}m(y)-\sum_{v\ne0}|P\cap C_v|/2$.

All these sums have polynomial bit length. To compute the first,
enumerate cliques $J$ of size one through three and count points
with $J(y)=J$, split by the common sign, $r$, and the bit
of any pin relevant to that singleton. An intersection
$P\cap\bigcap_{v\in J} C_v$ is a product across disjoint groups:
each pair of data axes is one group, and every other axis is
one group. Each group has at most 16 local states. Product
counts and product signed sums give counts of each sign
by addition and subtraction followed by division by two.
Additional restrictions on $r$ and on one data bit are local.
To isolate $J(y)=J$, subtract the contributions of strict
supersets by descending cardinality with the same restrictions,
or use inclusion-exclusion over supersets. All nonempty
intersections have at most three names. This is polynomial
in $q+|H|$, including the cost of arithmetic. The reader
does not run the logical computation or sum over its solutions.

For any system with a solution the displayed counts are exactly
the moments of the constructed table. Conversely, for a $[0,1]$-valued
table with these moments, double-pin zeros ensure that every
positive row uses at most one state per block. The singleton
moments for a block sum to its total moment, so every positive
row uses exactly one state in every block. These identities
follow directly from the three formulas, using the partition
of the base product by any single base axis. At a nonzero
tag, forbidden single-axis symbols and forbidden data pairs
have zero moments together with that tag, of order at most
three. They enforce $C_v$. The order-$L$ queries pinning all
but one block now impose the line sums of Section 3, so every
representative decodes to a solution of the relaxed logical
system. This establishes a bijection over $[0,1]$ and over
$\{0,1\}$. The deterministic applications below use systems
whose relaxed solution is unique and Boolean.

The compiler for the profile takes the finite logical template
to the reader and the fixed physical address encoding. Given
a circuit for logical variables indexed by name and logical
address, a representative can be evaluated with polynomial
overhead. At tag zero, sum the labels for the at most three
members of $J(y)$ and subtract from $m(y)$. In the other
direction, a specified ordinary variable at any address is
read at its tag using the positive member on each non-data
axis, and both data orientations zero. This is a valid
positive-sign point, computed by a polynomial-size circuit.

### Two size improvements

The following changes preserve the proof and the polynomial-time
construction of the reader. We write $h$ for the number of
variable names after the optional copying operation.

**A logarithmic number of graph axes.** Split a master of large
degree into a path of master copies, with consecutive copies
linked through fresh complement variables by two pair equations.
Attach at most one of its old occurrence links or bridges to each
copy, putting any pin on just one copy. The new variables are
uniquely determined by the master value, also over $[0,1]$.
The graph now has constant maximum degree $\Delta\le4$,
as no master or occurrence has more than two path or clique
neighbours plus its designated link. There are no triangles
other than the intended occurrence triples. The vertex count
grows by at most a constant times the number of old vertices
and edges.

For one axis assign independent fair bits $b_v$ to the vertices.
Use $A,B$ when $b_v=0$, use $D,C$ when $b_v=1$
and every neighbour has bit one, and use $A,C$ otherwise.
The only incompatible pairs of local supports are $A,B$
against $D,C$, which cannot occur across an edge. Every clique
still has a common symbol because it cannot contain both
incompatible types. Every fixed ordered nonedge $(u,v)$
is separated by the event that $b_u=0$, $b_v=1$, and all
neighbours of $v$ have bit one. This event has probability
at least $2^{-\Delta-2}$.

Orient each remaining nonedge in one arbitrary direction.
Assign the bits greedily to keep the conditional expected
number of these events at least its initial value. Each event
uses at most $\Delta+2$ bits, so conditional probabilities
are computable directly. Repeating on nonedges still
unseparated reduces their number by a constant factor per
axis, using $O(\log(h+2))$ axes in total. For private
exposures, greedily color $H$ in $\Delta+1$ colors. For
each color add an axis allowing $A,B$ on its class and
$A,C$ off that class. To expose a singleton choose its
private $B$, which excludes its neighbours. Nonneighbours
were already excluded. Every clique still has common symbol
$A$ on every color axis.

**Packing the logical indices.** Group the $q$ binary
logical bits into chunks of width at most $k$. Each chunk
now uses two axes $(a,t),(a',t')$, where the first component
is a chunk word and the second an orientation, with sign
$(-1)^{|a|+t}$ for Hamming weight $|a|$. The ordinary
rule is $a=a'$. A bridge for bit $j$ of this chunk
instead sets $t=t'=0$ and requires agreement at every
position except possibly $j$. These conditions are checked
by the same tag-plus-two-axes zeros. Each component remains
a product of two-point sets of opposite signs. A mismatch
can only be served by bridges for the one differing bit.
Choosing $a=a'$ and both orientations zero gives the
positive sign on the pair as before. The grouped counts
in the reader inspect at most $4\cdot 2^{2k}$ states per
pair of axes.

Together these modifications give
$$
 d=2\lceil q/k\rceil+O(\log(h+2)),\qquad
 N=O\bigl(h+2^k\lceil q/k\rceil+1\bigr).
$$
For $k=\lceil\log_2(q+2)\rceil$ and $h$ polynomial
in $q$, the degree is $O(1+q/\log(q+2))$.
The unpacked choice $k=1$ gives $N=O(h+q+1)$.

### Unsatisfiable systems

For Boolean feasibility one may also use systems with no
solution. In that case the third reader rule might give a
signed answer for a query pinning tag zero. To obtain a total
reader with every answer in range, replace each such answer
by its maximum with zero. For this extension, add
$\lceil\log_2(h+1)\rceil$ padding bits forced to zero
and answer all queries containing padding by zero. Since
$0\le m(y)\le |J(y)|+1$, the largest possible count
under any of these rules is at most $(h+1)|P|$.
This fits the physical capacity of every compatible query
avoiding padding. Each of the $|P|$ base points admits
the selected tag, or any one fixed tag if none is selected,
and at least $h+1$ choices of raw padding bits.

This changes no query of a feasible system. If a negative
zero-tag singleton were raised to zero, the sum over tag
singletons would exceed the total count. This is impossible
by the double-pin zeros. Otherwise all support identities
in the converse proof remain in force. The only line queries
needed to decode a solution either omit the tag or use a
nonzero tag. Hence the modified reader cannot create a
spurious solution.

## 5. Three applications

### Arbitrary NP verifiers

Let $R(u,w)$ be a polynomial-time verifier with $n$ input
bits and $p(n)$ witness bits. Use $q=n+p(n)$ address bits
and compute $v_0(u,w)=R(u,w)$ in the local gate template
using pinned input wires. For $j=1,\ldots,p(n)$ set
$$
 v_j(u,w)=v_{j-1}(u,w[j\leftarrow0])
             \lor v_{j-1}(u,w[j\leftarrow1]).
$$
The two ports along witness axis $j$ implement this equation.
Induction on $j$ proves that every bit is forced and that
$v_{p(n)}(u,0^{p(n)})$ is the acceptance predicate. There
is no unambiguity condition. Even if all witnesses accept,
the OR gates have unique outputs and unique internal flags.

If $\mathrm{NP}\subseteq\mathrm{P/poly}$, a single NP
predicate on $(1^n,u,w,j)$ can query the value of $v_j$
by guessing the first $j$ witness bits and retaining the
other bits. It has polynomial-size circuits by assumption.
The base verifier, ports, local logic and equation auxiliaries
are evaluable from polynomially many calls to that predicate.
The preceding encoder therefore gives small representatives.
Conversely a small representative decides the original
language by one designated read. This proves the asserted
equivalence. A uniform polynomial-time compiler on this
restricted format would imply $P=NP$, and $P=NP$ would
supply such a compiler when given the generating logical
template in the specified verifier format, by building the
extension predicates with the verifier hardwired.

### Quantified formulas

Replace the successive OR gates by the corresponding OR or AND
for each quantified bit, from the innermost quantifier outward.
The same construction forces every subformula value and its
auxiliaries. A universal polynomial-space algorithm evaluates
these values by depth-first recursion retaining the assignment
and current quantifier stack. Quantified Boolean formula
evaluation is PSPACE-complete. For an arbitrary polynomial-space
language, polynomial-time reduction to a quantified formula
followed by this evaluation may use a length-dependent quantifier
pattern given by a fixed universal alternating polynomial-time
machine. Equivalently, use polynomially many alternating pairs
of quantifiers and pad unused choices. An arbitrary input-dependent
choice of OR or AND at a step can also be computed by local
multiplexers from the pinned input wires. Thus polynomial-size
representatives for every fixed such uniform family are
equivalent to $\mathrm{PSPACE}\subseteq\mathrm{P/poly}$.

### Exponential-time tableaux

Let a fixed deterministic machine run on all $n$-bit inputs
in at most $T=2^{p(n)}$ steps, for a fixed polynomial $p$.
Use a one-tape simulation if necessary, increasing $p$.
After making its decision the machine returns to a designated
origin cell and writes a stable accepting or rejecting marker.
Allow enough additional time for the return, increasing $p$
again. A cell state consists of a tape symbol and, when
applicable, the unique head state. Each next cell is a fixed
function of itself and its two neighbours. Define this
function arbitrarily on illegal local configurations.

Take a cyclic tape of power-of-two length larger than
$4(T+n+1)$, with the origin halfway around and the initial
input written contiguously. There is no wraparound in the
computation of interest. The logical address consists of
$u$, a time and a tape index, both represented by binary
reflected Gray codes $G(k)=k\mathbin{\mathrm{xor}}(k\gg1)$.
Their widths are polynomial in $n$. The time range includes
$0,\ldots,T$, and the stable transition permits filling all
later addresses. Use a tape large enough also for the full
time range if needed.

Consecutive Gray words differ in one bit, including the wrap
from the last index to the first on a power-of-two cycle.
Indeed, if incrementing a nonfinal binary word toggles its
lowest $h+1$ bits, applying the Gray map to the difference
leaves just bit $h$. The last Gray word has just its top
bit set. Gray decoding and encoding, predecessor and successor,
and selecting the differing coordinate use polynomial-size
local circuits. By installing the two ports for every axis
of the corresponding address field, a local multiplexer can
read the selected neighbour.

At each address use variables for the cell state and auxiliary
variables for the left and right neighbours at that same
time. The neighbours are read through tape-axis ports on the
cell state. Read all three values at the preceding time
through time-axis ports on these signals. At time zero choose
the initial state by a local circuit of $u$ and the index.
At any later time assert the deterministic next-cell rule
on the three preceding values. Even if a cyclic predecessor
is read at time zero, the local output there is fixed by the
initial-state branch. Induction on time first determines
all cell states, then all neighbour and port variables are
forced. This proves existence and uniqueness of the whole
system, including unused multiplexing branches.

The address for the output signal at time $T$ and the
origin cell recovers the decision on $u$. In the relaxation,
the initial-state multiplexer forces the base states even if
the unused predecessor inputs are fractional. Subsequently
the predecessors are Boolean by induction. All cell states
are therefore forced, at which point every auxiliary flag
and both multiplexing arms are forced as well. Conversely all
cell states and their local auxiliaries are functions of
their addresses computable in deterministic exponential
time, by direct simulation if needed. The input format can
include $1^n$ to keep the size parameter explicit. If
$\mathrm{EXP}\subseteq\mathrm{P/poly}$, polynomial circuits
for this address predicate supply polynomial-size representatives.
All physical sizes, reader construction times and address
conversion costs are polynomial in the **logical** length $n$.

## Verification and context

Three-way line-sum transportation is known to encode general
integer programs. The direct construction here uses a growing
number of small axes and one tag. This permits the exponentially
many indexed tiles, the fixed-support Boolean labels, and a
polynomial-time reader even for arbitrarily partially specified
moments.
[De Loera and Onn, All Linear and Integer Programs Are Slim 3-Way Transportation Programs](https://doi.org/10.1137/040610623)

The finite signed tag test, the two-port reconstruction and
the fractional gate propagation are checked in the
[companion Lean file](IndexedMomentTableau.lean).
The full address construction,
the circuit simulations, asymptotic bounds and complexity
consequences are proved in the text.
