# A cubic barrier for compiling arbitrary modular vote lists

An exact moment reconstruction circuit can combine independently
selected modular votes. Sharing the feature wires and fusing the votes
cannot reduce the exponent of the feature count for a compiler that
handles every such list. The obstruction holds for the final majority
function and uses only logarithmically many residue bits.

## Hard family

Take $n=a+\ell+r$ input bits, split into a column address
$i\in\{0,\ldots,2^a-1\}$, a row address $j\in\{0,\ldots,2^\ell-1\}$,
and an integer $t\in\{0,\ldots,W-1\}$ with $W=2^r$.
Use the $2^a$ one-hot column indicators and all $\ell+r$ individual
row and value bits as the shared Boolean features. Their number is
$D=2^a+\ell+r$ and they cost $O(2^a)$ gates to produce, by recursively
splitting all column prefixes. This feature family is independent of
the hardwired votes.

Fix a modulus $q$ and cutoff $c$ with $(\ell+1)W\le c$ and $c+W\le q$.
For each row $j_0$ choose independently a threshold
$\tau_{j_0,i}\in\{1,\ldots,W\}$ in every column. Use one modular vote
at cutoff $c$ with residue
$$
c+t-\tau_{j_0,i}-W\operatorname{Ham}(j,j_0) \pmod q.
$$
This is a linear combination of the Boolean features with hardwired
residue coefficients. A one-hot column feature has coefficient
$c-\tau_{j_0,i}-W|j_0|$. Row bit number $h$ has coefficient $-W$
when $(j_0)_h=0$ and $+W$ when $(j_0)_h=1$. Value bit number $h$ has
coefficient $2^h$. The unreduced expression lies in $[0,q)$.
When $j\ne j_0$ it is below $c$. When $j=j_0$ it is at least $c$
exactly for $t\ge\tau_{j_0,i}$. The suffix pivot may be the all-zero
input because $t=0$ always gives a negative vote there.
[Lean modular calculation](VoteBatchBarrier.lean)

Use the $L=2^\ell$ row votes and $L-1$ constant positive votes. On any
input all row votes except the vote of row $j$ are negative. The
strict-majority output is exactly $1[t\ge\tau_{j,i}]$. If two threshold
tables differ, take an address at which their thresholds differ
and let $t$ equal the smaller threshold. It is a valid value and
distinguishes the outputs. Thus there are exactly
$$
W^{2^aL}=2^{r2^aL}
$$
different majority outputs in this family, for the same shared
features and cutoff. [Lean injectivity and count](VoteBatchBarrier.lean)

One can also use only AND monomial features. Take every monomial on
the first $a$ coordinates and the individual row and value bits.
Each one-hot column indicator expands as
$\prod_{h:i_h=1}x_h\prod_{h:i_h=0}(1-x_h)$ in these monomials.
Absorb this expansion into the hardwired coefficients modulo $q$.
The number of features, their circuit cost and the vote list length
are unchanged. The statement concerns this selected monomial family
of degree at most $a$.

## Counting the final circuits

Even when the $D$ shared feature wires are available as additional
inputs, a full-binary circuit with at most $s$ additional gates
has a description of $O((s+1)\log(n+D+s+2))$ bits. Encode two wire
indices and a two-input truth table per gate, and an output index.
For $s\le 2^n$ and $D\le 2^n$ this is $O(n(s+1))$.
The family therefore contains an output requiring
$\Omega(r2^aL/n)$ gates in any asymptotic regime where this ratio
diverges. The same lower bound holds when the compiler is free to
replace the shared feature circuit.

Set $\ell=2a$ and $r=a$ so $n=4a$. For large $a$ use
$$
q=2^{a+\lceil\log_2(2a+1)\rceil+2},\qquad c=q/2.
$$
The room conditions above hold, the modulus uses $O(\log D)$ bits,
and the hard majority has $2L-1=\Theta(D^2)$ votes. Its output
requires $\Omega(D^3)$ gates. The same argument works for any modulus
of $\Theta(a)$ bits by taking $r=\lfloor(\log_2q)/2\rfloor$ and
$c=\lfloor q/2\rfloor$ for all sufficiently large $a$.

This rate is sharp on the displayed scaling. Compute the arbitrary
table $(j,i)\mapsto \tau_{j,i}-1$ as an $r$-bit output and compare it
with $t$. An arbitrary Boolean function on $u$ inputs has a circuit
of size $O(2^u/u)$ by splitting off
$v=\lfloor\log_2(u/4)\rfloor$ low bits. Share the low-bit library
of all $2^{2^v}$ functions and the $2^{u-v}$ high-address indicators.
For each high address gate the selected low-bit function by its
indicator, then take their disjunction. The library costs at most
$O(2^{2^v}2^v)$ gates, which is $o(2^u/u)$.
Repeating the high-address combination for each of $r$ output bits
and adding the comparison gives $O(r\,2^{a+\ell}/(a+\ell))$ gates.

## Relation to exact moment reconstruction

The bound concerns a compiler for arbitrary modular vote lists over
fixed inexpensive features, with the majority as its only output.
It also holds in the short-modulus model. A subcubic reconstruction
could still use fewer votes or exploit correlations imposed by
lexicographic minimality. In particular for $D$ Boolean features
there are at most $(2^n+1)^D$ exact profiles on a fixed domain.
The lexicographic selector has only one output per profile.
The counting family above uses freedom beyond those profiles,
so it gives no cubic lower bound for exact moment reconstruction.

Lean checks the residue test and cardinality of the threshold-table
family. The implementation of the modular votes and the gate-list
count are proved in the text.
