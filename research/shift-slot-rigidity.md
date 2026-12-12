# Which ordered letters can replace the saturated shift in a quartic packet

After dropping one or more low output rows, the quadratic state part of the saturating left shift determines the entire ordered primitive up to its polarity. Even a weaker hypothesis on one input derivative forces the same dichotomy. In a two-control scheduler with an added mode bit, a single primitive can change only within this class if the other three quadratic signatures are fixed.

## A two-polarity classification for projected shifts

Let $n=m+k$ with $m,k\geq 1$. States are $n$ bits in numerical order and outputs are $m$ bits in numerical order. Write $h=x_{n-1}$ for the highest input bit. Let $d=x_{k-1}$ be the input bit at the location shifted into the lowest retained output. Denote the lowest output unit vector by $e_0$. Suppose a nondecreasing map $F$ has, for every fixing of the other input bits, the following XOR derivative in $d$:

\[
\Delta_d F(x)=v+h e_0
\]

for a fixed output vector $v$. Then $v$ is zero or $e_0$. If $N=2^n$, $M=2^{n-1}$ and $s=2^{k-1}$, the only two maps are

\[
F_+(x)=
\begin{cases}
\lfloor x/s\rfloor & 0\le x<M,\\
2^m-1 & M\le x<N,
\end{cases}
\qquad
F_-(x)=
\begin{cases}
0 & 0\le x<M,\\
\lfloor (x-M)/s\rfloor & M\le x<N.
\end{cases}
\]

Fix arbitrary values of the input bits below $d$, and consider the remaining $m+1$ input bits in increasing order. If $v$ is neither zero nor $e_0$, both derivatives at $h=0,1$ are nonzero. All $2^m$ disjoint pairs that flip $d$ would strictly increase. The $m$-bit output chain has only $2^m-1$ strict increases available.

Thus on one of the two input halves the derivative is exactly $e_0$. On that half, each input pair maps to an even output followed by the next odd output, by order. Consecutive pairs are strictly separated because the preceding odd output cannot equal the following even output. These $2^m$ outputs exhaust the target in order. The other input half must be constant at the appropriate end by monotonicity. The half and its output assignment are independent of the fixed bits below $d$, proving the classification for the entire raw chain. [Lean checks of the numerical argument](ShiftSlotRigidity.lean)

For example, let

\[
L_+(x)=\min(2x,2^n-1),\qquad L_-(x)=\max(2x-(2^n-1),0).
\]

The projected maps $L_+(x)\mathbin{\gg} k$ and $L_-(x)\mathbin{\gg} k$ are exactly $F_+$ and $F_-$. If a quadratic $F$ differs from $F_+$ only by an affine function of all input state bits, its derivative in $d$ differs by a constant vector. The two-polarity theorem applies. The hypothesis on the derivative allows additional nonlinear terms independent of $d$ before monotonicity forces the conclusion.

## The unprojected case

On $n$ bits with $n\geq3$, the ordered maps whose state-quadratic part is that of $L_+$ are also finite in number. There are four with an active lower half, as listed below, and their four bitwise reflections. Put $M=2^{n-1}$, $N=2^n$ and $t(x)$ equal to the highest of the $n-1$ low input bits.

| Lower half $x<M$ | Upper half $x\geq M$ |
|---|---|
| $2x$ | $N-1$ |
| $2x$ | $N-2$ |
| $2x+1$ | $N-1$ |
| $2x+1-t(x)$ | $N-2+t(x)$ |

To prove completeness, restrict to the two input halves. Both maps there are affine, and the xor of their column vectors for input bit $i<n-1$ is the unit output vector of weight $2^{i+1}$. On one half the lowest column consequently has pivot of weight at least two. For an affine ordered map, the highest pivot of a nonzero column is literally its input bit. Indeed flipping that bit increases the numerical output, and the highest differing row must increase from zero to one for every fixing of the other input bits. The pivots are distinct and increase with input significance, by comparing the unit input words. A zero higher column would contradict order of those unit words. Thus on the active half every input column is nonzero, and projecting away the lowest output bit leaves an injection. Its raw output span is at least $2M-3$.

The span on the other half is at most two. The image of an affine map has power-of-two cardinality, and every nonzero input column has its own pivot row. Thus on this other half there is at most one nonzero column. If there is one, it must be the most significant of the $n-1$ low input bits. By reflection assume the active half is the lower one. For all columns below that most significant bit, the active map has exactly the left shift column. Their pivot rows are all output positions $1,\dots,n-2$. The remaining column is nonzero and has pivot $n-1$, and none of the already identified pivot rows can depend on it. Hence the active output above its lowest bit is exactly the low input word. The other half can vary only in its lowest output bit and only with $t$.

It remains to compare the boundary. The active lower half has outputs $2x+\epsilon(t(x))$. If $\epsilon$ is zero or one constantly, the monotone upper half has the constant choices in the first three rows. If $\epsilon$ varies, the inactive half has two aligned consecutive outputs, so its minimum is at most $N-2$. Its minimum must also bound the active maximum $N-2+\epsilon(1)$ from above. This forces $\epsilon(1)=0$ and gives the fourth row. Every listed map has affine difference from $L_+$ and is ordered, as is every reflection.

## How this constrains a packet reset

Consider a decoder with independent phase bits $a,b$ and a sector bit $z$. After fixing the other clock fields, each of the four phase slots in each sector has a state polynomial of degree at most two in the upper rows. If the whole decoder has joint degree at most four, the xor of the four homogeneous state-quadratic parts agrees between the two sectors, row by row. Otherwise a term $zab\,x_i x_j$ would survive. Therefore in a helper sector that changes only one upper primitive, the changed primitive must have the same state-quadratic part as the original.

Applied to the [quartic guarded packet](./quartic-guarded-up.md), the upper part of its left-shift slot has the saturated-shift signature. Modifying that slot alone can choose the opposite saturation polarity. A shift with a different action on the active block requires compensating its quadratic signature in another slot or changing the scheduler.

State reflection is available without a degree increase. For a joint-degree-$d$ decoder $P(x,t)$, conjugation by full bitwise reflection gives $P^{\mathrm{rev}}(x,t)=\mathbf 1+P(\mathbf 1+x,t)$. The difference $P^{\mathrm{rev}}+P$ has degree at most $d-1$ when $d\geq 1$. Every state-containing monomial loses a state variable after cancellation, and every pure-clock term cancels. One extra selector bit consequently chooses the packet or its reflected packet at the same joint degree. Their live codes lie in opposite physical bands, so reusing one common work code needs an ordered bridge.

A bridge need not subtract an offset. If it halves the work $k$ times, use the low block $C+i$ and upper destinations $2^k(C+f(i))$. Choose $C$ large enough that all upper destinations are above the low block. The usual descending-source upward factorization reaches these destinations without unintended merges. Applying the bridge returns to the same low encoding. For $k=O(\log m)$ and $C=O(m)$ the physical width in this construction would be polynomial. The missing step remains an implementation of the bridge with the quartic packet coefficient budget.

Lean proves the disjoint-increase bound and both active-half identities. A separate replay enumerates all monotone maps for the projected cases on eight and sixteen physical states and for the full-output case on eight states. It also checks the eight full-output formulas through 256 states. [Lean audit](shift-slot-rigidity-audit.log) · [Replay](check-shift-slot-rigidity.py) · [Replay output](shift-slot-rigidity-replay.log)
