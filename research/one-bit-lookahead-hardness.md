# One-bit lookahead already permits PSPACE-complete ordered trajectories

Number the raw state bits from most to least significant. A decoder has
**one-bit lookahead** if output row \(i\) depends only on the clock and on raw
state bits through \(i+1\). At the last row it may read the whole input.
The state is the full binary numerical chain. Raw time is binary.

Over every fixed finite field, exact endpoints of succinct ordered
joint-degree-three words are PSPACE-complete under this restriction. It is also
PSPACE-complete to distinguish full product rank two from three. Forced labels
of coherent cuts are PSPACE-complete on safe graphs of exact full product
rank two even when all raw states are allowed as starts. The latter hardness
uses one graph per input length and a probe address given by projections and
constants, as in the underlying rank construction.

## Dependency audit of the compiler

Use the [cubic ordered compiler](wide-cubic-ordered-compiler.md). Its work
register has leading word \(V\), carry \(B\), and tail \(T\). All scratch
bits follow the entire work register. A raw clock bit chooses the left or
right phase. In the left phase, as a map on the entire \(s\)-bit raw state
\(x\), the letter is
\[
  x\longmapsto \min(2x+1,2^s-1).
\]
Indeed, if the first raw bit is zero, every row except the last copies the
immediately following raw bit and the last writes one. If the first raw bit is
one, the work saturates and all scratch rows also write one. Each nonlast row
is therefore \(x_0\lor x_{i+1}\) when indices start at zero. At every internal
cut, the all-zero word and the word with only \(x_{i+1}\) set give equal input
prefixes through \(i\) and different output bits at \(i\). Thus a left letter
has no closed internal cut.

The right phase has a closed prefix after its first two bits and after every
later bit. On the high branch, the update of \(V\) subtracts \(2M\), changing
its leading pair \(10\) to \(01\) or \(11\) to \(10\), and leaves all other
\(V\) bits unchanged. On the low branch, \(V\) shifts right. The first two
output bits are respectively \(x_0x_1\) and \(x_0(1-x_1)\), where \(x_0,x_1\)
are the first two raw bits. After them every output in \(V\) reads only its own
bit or an earlier one and the leading control bit. The new carry is \(AB\) with
\(A=V\bmod 2\). The first output in \(T\) is \(A\oplus B\), and the lower
outputs in \(T\) read its right-shifted old bits and the old carry. Here
\(A\oplus B=A+B-2AB\) as an integer polynomial on Boolean inputs. A scratch
row's use of \(A\), \(B\), \(T\), or selected bits of
\(\lfloor T/2\rfloor\) always reads a **higher** raw position. The circuit
trace tests and independent pads read only raw clock bits. The rank-two
construction's extra comparison with \(A\) also writes below the entire work
register and reads only higher raw positions. Thus scratch writing requires
no future state bits.

Choosing the mode with the raw phase bit preserves the dependency bound,
and each mode retains its existing proof of order. The output rows are the
same explicit cubic polynomials used in the source reductions, with their
existing projection encodings, safeties, rank promises and horizons.
Polynomial-space simulation stores one raw state and a binary clock
counter. Testing rank two versus three also uses polynomial space by
enumerating raw start states and counting distinct endpoints, which occur
consecutively in the ordered list of endpoints.
[Cubic compiler](wide-cubic-ordered-compiler.md) ·
[Full-rank and forced-probe construction](joint-cubic-wide-rank.md)

## The locality boundary

With no lookahead the decoder is bit-triangular at every clock. In odd
characteristic the fixed-width-block algorithm applies with singleton blocks,
giving deterministic polynomial-time endpoints and rank-one testing. The
cubic words above give PSPACE-completeness when each row may also read the
next raw bit. The left phase has a run of open cuts as long as the state
word minus one, while the right phase needs only its leading pair as a
two-bit block.
[Bounded-block theorem](block-triangular-odd-cubic-trajectories.md)

Lean checks the row-wise dependency of the phase selection, the closed cuts
of the right mode and the witness opening each internal cut of the left
mode. The polynomial and reduction proofs are those of the linked
constructions, together with the dependency audit above.
[Lean](WidePacketLookahead.lean) · [Axiom audit](wide-packet-lookahead-audit.log)

