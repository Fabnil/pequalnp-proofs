# Identity submatrices and wire cuts for the circuit-size indicator

Let \(N=2^k\) and \(s=k^{\lceil\log_2 k\rceil}\).
Partition the \(N\) truth-table positions into \(A,B\).
The matrix \(F_{A,B}\) is indexed by Boolean tables on
\(A\) and \(B\) and accepts their concatenation exactly
when it has a circuit with at most \(s\) gates over the full two-input
Boolean basis. The input wires to such a circuit are the
\(k\) address bits. The input wires to a circuit deciding
\(F_{A,B}\) are instead the \(N\) table bits.

[Uwe Schwarz's Desk finding 903b81c1d91860f8](https://opengoat.com/c/pnp/t/4e4e7e45a888c03da77665a7f41fda159ca58a6757ad025c360f2789b79133c9.json)
proved the sharp rational-rank estimate on every equal
position partition. We use its rooted circuit count and
replicated affine lookup. They also give an identity
submatrix of order \(2^{(1-o(1))s\log_2 s}\) whenever
\(\min(|A|,|B|)=\omega(s\log s)\).

## Matching and independent set

The number \(E\) of accepted full tables is at most
\(2^{(1+o(1))s\log_2 s}\). To see the count, trim all unused
gates and start the encoding at the output. Enumerate gates
in order of discovery when scanning both operands of each
discovered gate. A rooted graph with \(t>0\) gates uses
\(4t\) operation bits and \(2t\) new-gate flags, with \(t-1\)
discoveries. Thus \(t+1\) explicit pointers to at most
\(k+t+1\) objects suffice. These objects include the free
false wire for invalid indices. A zero-gate output is an
input or false. Sum this count over \(t\le s\).

Construct accepted tables with distinct \(A\)- and
\(B\)-restrictions as follows. Write \(L=\lceil\log_2 s\rceil\),
\(l=\lceil\log_2 L\rceil\), \(r=L-8l\), \(q=L-4l\),
\(C=2^q\), \(G=\lfloor(1-1/L)s/C\rfloor\),
\(p=\lceil\log_2(Gr)\rceil\), and \(d=p+q\).
Use a grid of \(Gr\) rows and \(C\) columns encoded in \(d\)
bits. It has \(K=GrC=(1-o(1))s\log_2 s\) cells.
The whole target address space has at most \(2K\) cells.
For a uniformly random affine map on the \(k\) original
address bits into these \(d\) bits, the number of points of
either side at any specified cell has mean \(|\mathrm{side}|/2^d\)
and variance at most its mean by pairwise independence.
The expected number of grid cells missed by either side is
at most \(K2^d(1/|A|+1/|B|)=o(K)\).
One affine map therefore has a common image on \(K-o(K)\)
grid cells. Allow arbitrary bits only on those cells.

For each group of \(r\) rows, precompute all subset ORs of
its row indicators. For every column select one of these ORs
per group, take their OR, and conjoin the column indicator.
The OR over these columns computes the table. The gate cost
is \(GC+O(kd+pGr+qC+Gr2^r+C)\). The error term is \(o(s/L)\)
since \(G=\Theta(L^4)\), \(r=\Theta(L)\), \(C=\Theta(s/L^4)\),
\(d=O(L)\), and \(L=\Theta((\log k)^2)\). This fits the
budget \(s\), including the affine map and indicators.
Each varied cell has a preimage in both sides. The accepted
tables thus give a matching of size
\(M=2^{K-o(K)}=2^{(1-o(1))s\log_2 s}\).

On the matching indices put an edge between two vertices
whenever either crossed pair is another accepted table.
There are at most \(E\) edges. Ordering vertices at random
and keeping each vertex preceding all its neighbors gives
an independent set of expected size \(\sum_v1/(1+\deg v)\),
at least \(M^2/(M+2E)\) by Cauchy–Schwarz. Restricting the
row and column sets to those indices gives the claimed
identity submatrix. It yields a fooling set for accepting
rectangles. Both deterministic and nondeterministic
accepting communication therefore require
\((1-o(1))s\log_2 s\) bits. The upper bound uses \(\log_2 E+O(1)\)
bits by indexing accepted row restrictions for deterministic
communication or accepted pairs for certificates.

## Rank under weights and errors

Any matrix over any field with this support has the same
exponential rank lower bound. Its restriction to the
identity submatrix is a diagonal matrix with nonzero
diagonal. The upper bound \(E\) holds by counting nonzero
entries. This proves the same sharp log-rank asymptotics
without a choice of weights on the accepted entries.

A real matrix may also have nonzero entries on rejected
inputs. Restrict it to the \(M\) matching pairs in their
matching order, and suppose every diagonal entry has
magnitude at least \(a>0\). Writing \(W\) for this square
restriction, one has
\[
\operatorname{rank} W\ \ge\ a^2M^2/\|W\|_F^2 .
\]
First flip row signs to make the diagonal positive. The
orthogonal projection onto the column space of the result
has squared Frobenius norm equal to the rank. Its inner
product with the result is the trace, at least \(aM\).
Cauchy–Schwarz gives the bound. In particular the sharp
exponent survives if \(a\ge2^{-o(s\log s)}\) and
\(\|W\|_F^2\le2^{(1+o(1))s\log_2 s}\).

## Distinct crossing wires

Consider any finite deterministic acyclic circuit of
fan-in at most two testing the exact indicator, on the
\(N\) data input wires. Fix the input partition \(A,B\) and
assign every internal gate to one side. A crossing source
is an input or gate output on one side read by a gate on
the other side. Count a source once even if its value is
reused by many gates. Let this count be \(c\).

For each of the \(2^c\) assignments \(t\) to crossing sources,
evaluate the gates on each side locally in topological
order with the incoming values supplied by \(t\). Its
local check compares each outgoing value with \(t\).
The output side also checks that the output is one.
An output wire may be an input, in which case that
input's side checks it. Public constants require no
transcript coordinates. The same argument treats constant
gates as locally evaluable gates with fixed outputs.
Induction over the global topological order shows that any
assignment passing both outgoing consistency checks uses the
actual global evaluation values. The global evaluation supplies
one consistent assignment. This holds with messages in both
directions.

The indicator therefore equals
\(\sum_t L_t(x) R_t(y)\) where the factors are Boolean local
checks. A pair has at most one accepting term. In
particular the rank is at most \(2^c\) over every field.
[Lean checks the matrix factorization and rank bound from transcript uniqueness](UniqueTranscriptRank.lean).
For \(\min(|A|,|B|)=\omega(s\log s)\), the lower bound
above gives \(c\ge(1-o(1))s\log_2 s\).

## Treewidth consequence

The underlying undirected graph includes one vertex for
every data input and every gate, with edges given by
operand wires. A tree decomposition of width \(t\) has
a bag \(S\) of size at most \(t+1\) balancing the \(N\)
input vertices. Assign each input vertex's unit weight
to one containing bag and take a weighted centroid of
the decomposition tree. Every connected component off
that bag has at most \(N/2\) input vertices.

If \(|S|\le N/8\), group components until the first side
has at least \(N/4\) inputs. It then has at most \(3N/4\),
and the other side at least \(N/8\). Put the input vertices
of \(S\) on the first side and assign each gate of \(S\)
to the side of the majority of its operands outside \(S\),
with ties arbitrary. Each gate of \(S\) now has at most
one crossing operand source outside \(S\), by fan-in two.
Every crossing source is either in \(S\) or an operand of
such a gate. Thus \(c\le2|S|\).
Both sides are large enough for the rank bound, giving
\[
t+1\ \ge\ (1/2-o(1))s\log_2 s .
\]
When \(|S|>N/8\) this inequality already follows from
\(s\log s=2^{o(k)}\).
