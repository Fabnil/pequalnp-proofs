# The six-letter classification for width-three rank-two cuts

Consider closed, fixed-grammar words on $0<1<2$, with no raw input
queries. Every nonempty interval of letters has rank two. The graph
has a fixed start and avoids a fixed final forbidden state. A
coherent cut contains the start, propagates through every layer,
and omits the final forbidden state. Its input is the binary layer
address and the state.

There are six nondecreasing rank-two maps on this chain, written
by their three images. The following are the **minimal alphabets**
that can force every function in $\mathsf{P/poly}$ by a read-once
projection into the layer address.

| Alphabet | Reflected alphabet |
| --- | --- |
| $\{022,001\}$ | $\{002,122\}$ |
| $\{011,022,002\}$ | $\{112,022,002\}$ |
| $\{011,001,122\}$ | $\{112,001,122\}$ |

Reflection conjugates each map by $q\mapsto 2-q$ and leaves the
probe state $1$ fixed. For an alphabet containing one of these
six, a polynomial-size grammar family forces the projected readout
in **every** coherent cut. With each other alphabet, **some** cut
always has an $O(a+1)$-size OBDD on the $a$-bit address and state
input. In particular, allowing nonidempotent letters reduces the
minimum alphabet size from three to two. The two opposite shifts
by themselves still admit easy cuts.

## Constant-length return blocks

Write $L=\{0,1\}, M=\{0,2\}, R=\{1,2\}$. For each of the three
displayed alphabets, choose the listed base pair, use its upper
state as the actual track and its lower state as the forbidden
track, and use these four-letter blocks.

| Alphabet | Base pair | Idle letter | Block for one | Block for zero |
| --- | --- | --- | --- | --- |
| $\{022,001\}$ | $M$ | $022$ | $001,022,022,022$ | $022,001,022,022$ |
| $\{011,022,002\}$ | $M$ | $022$ | $011,022,022,022$ | $022,002,022,022$ |
| $\{011,001,122\}$ | $L$ | $011$ | $011,011,011,011$ | $122,001,011,011$ |

Both blocks preserve the two tracks and return them to their base
states. After the first letter of the one block, the upper track
reaches state $1$. In the zero block, the suffix formed by the
last three letters sends hypothetical state $1$ to the lower base
state. These claims follow directly from the displayed tables.

Given a nonempty binary SLP expansion $W$ of length $N=2^b$,
prefix one idle letter, replace each bit of $W$ by its block, and
append $4N-2$ idle letters. The singleton start is $1$, which
the first idle sends to the actual base state. The final forbidden
state is the other base state. The idle fixes both base states.
Thus the whole word sends the starts $1$ and the forbidden base
state to distinct states, and every letter has rank two. If an
interval merged their current images, the entire word would also
merge them. Consequently every nonempty interval has rank two.

Probe state $1$ at layer $4t+2$ reads $W[t]$ in every cut.
The complete graph has $8N$ layers. The binary address $4t+2$
uses a leading constant zero and the two low bits $10$, so neither
copying inputs nor arithmetic on them is needed. The graph SLP uses
the original rules with constant-size replacements for each terminal.
The idle tail contributes $O(\log N)$ productions by repeated
doubling. The reflected cases use the reflected idle and blocks.

The [greedy register construction](slp-cut-projection-universality.md)
gives a binary SLP of $O(s\log(s+2))$ rules whose bit at a read-once
projected address computes any fixed Boolean circuit of size $s$.
The blocks transfer this to every cut. Ordinary polynomial-size
suffix evaluation gives the converse for forced readouts, including
the graph descriptions and address sizes.

## The maximal easy palettes

If an alphabet contains none of the six hard ones, it is a subset
of one of the following four palettes. This is a finite inclusion
classification of the $64$ subsets of the six letters.

- $\{002,022\}$. Both letters fix the shared image $M$.
  After the first transition, the actual state stays fixed.
  The forward singleton cut uses one test for layer zero.
- $\{001,122\}$. A shift followed by the same shift has rank one.
  The admissible word therefore alternates. After the first
  transition the image pairs alternate between $L$ and $R$.
  The actual ordinal within the pair stays fixed by monotonicity.
  The forward singleton cut uses the parity of the address and
  a separate layer-zero check.
- $\{011,022,112,122\}$. Once a prefix reaches image $R$,
  every remaining letter must be $112$. Indeed, the other
  three available letters merge the two states of $R$.
  Before the first $R$-image layer, the noninitial prefix images
  are $L$ and $M$. On every transition internal to that
  prefix, the letters are $011$ or $022$, with common kernel
  classes $\{0\}$ and $\{1,2\}$.
  Include the whole kernel class of the actual track at these
  internal source layers. Every point of this class maps to the
  actual track at the next layer. At the last layer before
  the first $R$-image, include only the actual state. The
  same singleton choice applies at layer zero and at the final
  layer, including when there is no $R$-image. The actual state
  is constant after entry into $R$, so the suffix uses a
  constant singleton. This gives a coherent cut using a fixed
  number of address comparisons.
- $\{001,002,011,112\}$. Reflect the preceding construction.

An empty word just needs the safe start. An address comparison
with a fixed value has a linear OBDD in most-significant-bit
order, and a fixed number of comparisons plus parity can be
tracked together with a constant number of states per address bit.
The needed addresses, including the first $R$-image, are
precomputed from lengths and first occurrences in the SLP.
Every construction selects a safe terminal state and does
not depend on whether the forbidden state lies in the final
prefix image.

Read-once projections preserve OBDDs, and OBDDs are a subclass of
DNNFs with linear overhead. The explicit monotone CNF family in the
earlier [compressed-address lower bound](slp-addressed-cut-lower.md)
has exponential DNNF size. It follows that an easy alphabet cannot
force all of $\mathsf{P/poly}$ under these projections.

## Why a phase distinction matters

Use a graph on image pairs. A letter of split $k$, defined to
map $q<k$ to its lower image, can follow image pair
$\{\ell,h\}$ exactly when $\ell<k\le h$. Given an actual upper
track, a pair $L$ forces the probe $1$ in the cut, and a next
letter of split $2$ forces it out when the lower final track is
forbidden. The mirror statements apply to an actual lower track.

The shift-only pair visits both extreme image pairs in one
strongly connected component, but in different parity phases.
A criterion that merely tests whether both labels occur somewhere
in a component would incorrectly declare this alphabet hard.
The blocks above synchronize the two label contexts at the same
probe offset.

## Verification

[RankTwoAlphabets.lean](RankTwoAlphabets.lean) verifies the six maps,
the alphabet inclusion dichotomy, the return words and probe
conditions, the finite adjacency facts for the easy palettes, and
the exact-rank and forced-label construction for all binary words.
The grammar and OBDD accounting is given in the text.
