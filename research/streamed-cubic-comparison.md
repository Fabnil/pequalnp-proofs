# A streamed cubic comparison and a barrier for scheduling it

An adjacent move on an ordered chain of $m=2^n$ logical states has a $2n+3$-letter implementation on the full numerical binary chain of $4m^2$ physical states. The letters come from a fixed number of templates. Each output has joint Boolean degree at most three in the physical state and the supplied template parameters. An implementation for the move at $t$ uses the bits of $t$ in forward and reverse order. This is a different interface from the [state-quadratic lift](quadratic-binary-chain-lift.md), whose individual letters use different state coordinates selected by an unrestricted binary address decoder.

An exponentially long schedule of pushes and pops can collapse to a short replay. A state-independent raw binary-clock schedule with bounded-degree push, pop and symbol selectors, a legal empty start, and height bounded by $H$ can be evaluated by replaying at most $[4(H+1)]^D$ letters, where $D\geq1$ bounds the clock degree. With $H=\operatorname{poly}(n)$ and fixed $D$, such a schedule cannot produce all $n$-bit target stacks at a fixed local address. This restriction applies even if the binary clock has exponentially many addresses in $n$.

## Two ordered comparison letters

Write the state as $(G,J,V)$ in numerical order, with $G,J$ its two most significant bits and $V$ a $K$-bit payload. Prefix 00 is a lower lock, prefixes 01 and 10 are live, and prefix 11 is an upper lock. In a live state $G$ is the current data bit. Set $L=G+J$, and let $P$ be the highest bit of $V$. All bit formulas are over $\mathbb F_2$.

Let $R_a(V)$ shift the payload right, inserting $a$ at the top. Let $S_d(V)$ shift it left, inserting $d$ at the bottom. A comparison bit $b$ and a padding bit $d$ are supplied to a forward and a backward letter. In the forward letter put

\[
A=L(1+G+b),\qquad I=(1+L)(1+G+b),\qquad B=R_{G+L}(V).
\]

Its outputs are

\[
G'=G+A(G+P),\qquad J'=G'+A,\qquad V'= B+A\bigl(B+S_d(V)\bigr)+I(B+V).
\]

A live match consumes its current bit and loads $P$ as the next one. A mismatch with bit $G$ moves into lock $GG$ and inserts $1+G$ into the payload. A previously locked state on the side $G=b$ is fixed. A previously locked state on the other side inserts $G$ into its payload. Thus a newly locked input sits above all older lower locks or below all older upper locks, as appropriate.

In the backward letter put $W=(1+L)(G+b)$ and $U=W(P+G)$. Its outputs are

\[
G_0=G+L(G+b),\qquad J_0=G_0+L+U,\qquad
V_0=V+L\bigl(V+R_G(V)\bigr)+W\bigl(V+S_d(V)\bigr).
\]

A live input is restored to live head $b$, reinserting its current head into the payload. A lock on side $G=b$ is fixed. The other lock is decoded from its payload head $P$. If $P=G$, it remains locked. If $P=1+G$, it returns to live head $G$. Both cases shift the payload left, discarding the inserted head. These formulas have joint degree at most three, including both supplied bits. In each product outside of the internal degree-two guards the remaining bit expression is affine.

Both letters are nondecreasing on the **entire** raw binary chain. For $b=0$, the forward letter maps the lower lock to itself, the live half with $G=0$ into the live interval, the live half with $G=1$ into the lower half of the upper lock, and the old upper lock into its own upper half. For $b=1$, it maps the old lower lock into its own lower half, the live half with $G=0$ into the upper half of the lower lock, the matching live half into the live interval, and the upper lock to itself. The letter preserves order within each listed interval. In the matching interval, the payload head $P$ moves to the output head and retains its priority over the rest of the payload. The backward letter maps the respective intervals back in the same order. Within a live input its reinsertion of $G$ retains that bit's priority. Within a lock that shifts left, $P$ is constant on each half and the rest is shifted without a wrap inside that half.

The backward letter undoes the forward letter on every raw input whose payload ends in $d$. A former match has $R_P(S_d(V))=V$. A shifted lock or mismatch loses only an old bottom bit $d$, which the backward letter reinserts. A lock on the fixed side is untouched both times. The formulas allow an arbitrary number of matched or mismatched upper and lower locks with this same inverse law. [Lean checks of order, range and the inverse law](StreamedCubicComparison.lean)

## An exact adjacent move

Take $K=2n$. For a logical word $x$, its canonical encoding is live with $G$ equal to its highest bit, its remaining $n-1$ bits next in the payload, and $n+1$ trailing zero bits. This encoding is increasing. For direction up put $d=0$, and for direction down put $d=1$. The first letter sets the trailing padding to $d$. The last clears it. Both are globally nondecreasing affine maps because they keep the high prefix and set the same low suffix in every high-prefix block.

Between those padding letters, compare with the bits of $t$, highest first. While a word agrees with the corresponding prefix of $t$, the live head is its next data bit. The first mismatch sends it to the lock on its side of $t$, and every later comparison keeps it on that side. The payload has at least $n+1-j$ trailing copies of $d$ after $j$ forward letters. An individual letter can delete at most one such bit. At the midpoint only $t$ is live.

If moving up, the first bit at which $t$ and $t+1$ differ has target bit zero and $t+1$ bit one. All later bits of $t$ are one and all later bits of $t+1$ are zero. At the mismatch the neighbor consequently has an all-zero payload and is sent to the minimum point of the upper lock. All later comparisons have $b=1$ and fix that point. If moving down, the first differing target bit is one and the neighbor's bit zero. Later target bits are zero and later neighbor bits are one. The same argument sends $t-1$, with all-one payload, to the maximum point of the lower lock and fixes it there. These statements require the indicated neighbor to exist.

Apply a middle letter that fixes both locks and sends the entire live interval to the minimum upper state for $d=0$ or maximum lower state for $d=1$. This is nondecreasing. Its outputs are

\[
G'=G+L(G+1+d),\qquad J'=J+L(J+1+d),\qquad V'=V+L(V+d\mathbf 1).
\]

They have joint degree at most two. The image of $t$ has now become the midpoint image of $t+1$ or $t-1$, and no other encoded state changes at this letter. Apply the backward letters in reverse order and clear the padding. By the inverse law this maps $t$ to its desired neighbor and fixes every other encoded word. The total number of letters is $2n+3$. At most six templates suffice including the two padding writes and the optional identity. This gives a fixed-template implementation of adjacent moves before any requirement to synthesize their parameters from a raw binary clock.

## Exact replay bound for fixed-degree stack commands

Let $s$ be the number of raw clock bits. The clock visits integer addresses $0,1,\ldots,T-1$ in order, where $0\leq T\leq 2^s$. Let $P_+(a)$ and $P_-(a)$ be the bits selecting push and pop of one symbol at address $a$, with both zero for no operation. They never both equal one on valid addresses. The pushed symbol is supplied by its own bit $C(a)$. The commands are independent of the stack. The height starts at zero and always lies in $[0,H]$, including the height at $T$. A pop on the empty stack is excluded by this promise. If the implementation uses different inverse letters for different symbols, the extra requirement that each pop match the current top is a promise as well. The claim holds with any outside parameters fixed, provided the resulting time polynomials have degree at most $D$. For the replay algorithm their evaluations must also be available, for example by an explicit algebraic normal form.

If a Boolean polynomial $Q$ in $h$ bits has degree at most $D$, then its Hamming weight on its full cube is divisible by $2^{\lceil h/D\rceil-1}$ for $h\geq1$. In the integer sum of $(-1)^{Q}$, expand the product of the terms $1-2M$ over the squarefree monomials $M$ of its algebraic normal form. A choice of $q$ monomials covering $k$ different variables gives a term $(-2)^q2^{h-k}$. Here $k\leq Dq$ and $k\leq h$, so $q+h-k\geq\lceil h/D\rceil$. This proves the divisibility for the signed sum. Since this sum equals $2^h-2\operatorname{wt}(Q)$, it proves the weight claim. This is the classical Reed–Muller weight divisibility. [Solomon–McEliece divisibility and its ANF proof](https://www.paris.inria.fr/secret/Anne.Canteaut/MPRI/rm.pdf#page=13)

Put $\lambda=\lceil\log_2(H+1)\rceil+1$ and $r=D\lambda$. An aligned block of $2^r$ full clock addresses varies only its $r$ lowest bits. The weight of each restricted command bit is divisible by $2^{\lambda-1}>H$. The algebraic height change on the block is the difference of these two weights and hence has that same divisibility. Actual height change lies in $[-H,H]$, so it is zero. Since the initial stack is empty, the stack is empty at every completed aligned boundary. At $T$ its precise contents are obtained by replaying from empty only the final incomplete block. If $s<r$, replay the entire word. In either case less than $2^r\leq[4(H+1)]^D$ steps suffice. [Lean checks of the aligned boundary and replay deductions](AlignedStackReplay.lean)

For the counting consequence, suppose $T$ is independent of a parameter $t\in\{0,1\}^n$ to be streamed. The high clock bits of the last block are then fixed. The stack at $T$ depends on $t$ only through the algebraic normal forms of the three restricted selector functions on at most $r$ bits. There are at most

\[
2^{\,3\sum_{j=0}^{\min(D,r)}\binom rj}
\]

possible triples of forms. For $H=\operatorname{poly}(n)$ and fixed $D$, this is $2^{O((\log n)^D)}$. For large $n$ it is fewer than $2^n$. A compiler consisting only of these clock-selected comparisons and their inverses cannot arrange for every $t$ to be the current comparison prefix at one fixed transfer address using a polynomial bound on active comparisons. The argument permits exponentially long stretches of clock addresses and cancellations. A schedule whose stage or symbol depends on an additional evolving state register is outside the hypothesis.

If the degree bound is joint in $t$ and the clock bits, every coefficient of a degree-$D$ low clock monomial is independent of $t$. The bound then improves to $2^{\,3\sum_{j=0}^{\min(D-1,r)}\binom rj}$.

### Starting with a nonempty stack

Even a height-one example can change the stack across an aligned block with zero net height. Start with symbol zero, pop it at the even slot and push symbol one at the odd slot. The whole computation, with arbitrary explicitly supplied initial stack and polynomial $H$, is in $\mathsf{FP}^{\mathsf{NP}}$ for fixed $D$ and polynomial-time clock evaluators. The same conclusion holds for an unaligned start address.

First replay any partial initial block. Each full aligned block then has zero net height. At fixed entering height $h_0$, the maximum drop below $h_0$ within a block is the number of its old top entries that the block overwrites. Other entries are left alone. No result for an overwritten entry depends on the incoming symbols because the commands are independent of those symbols. For each of the at most $H$ depths, ask whether there is a full block in a designated range that overwrites that depth. A certificate is one block address, and computing its maximum drop takes at most $2^r$ direct steps. Binary search with these NP queries finds the last overwriting block, if any. Replay the push and pop commands on dummy incoming symbols, ignoring any promised symbol match, and read the inserted entry. Entries with no such block retain their initial symbols. Replay the final partial block with the reconstructed stack.

The search for an overwriting block also has a deterministic quasipolynomial algorithm. Write an address inside an aligned cube as its high block index $u$ followed by its $r$ low bits. For each of the two command polynomials, the coefficient of a low monomial of size $j$ is a polynomial of degree at most $D-j$ in $u$. For a fixed depth, the overwrite predicate is some Boolean function of all these coefficients. Its degree in $u$ is therefore at most

\[
E=2\sum_{j=0}^{\min(D-1,r)}(D-j)\binom rj=O_D((1+\log(H+1))^{D-1}).
\]

Indeed, in the unique multilinear form of the Boolean function each coefficient is used at most once, and the total degree contributed by their substitution is at most the sum of their individual degrees. Coefficients with $j=D$ are constant and contribute nothing. Evaluating the overwrite predicate only requires replay of the two command bits in the block. Its algebraic normal form need never be expanded.

Decompose the queried range of block indices into aligned dyadic cubes. On each such cube, a degree-at-most-$E$ Boolean polynomial is zero exactly when it vanishes at every relative point of Hamming weight at most $E$. Each ANF coefficient is the parity on a cube of dimension equal to the size of its support, which proves this test. If $N$ counts the input description and clock bits, the running time is bounded by a polynomial in $H$ times $N^{O_D((1+\log(H+1))^{D-1})}$. It is quasipolynomial for polynomial $H$, and polynomial for fixed $H$ or $D=1$. The NP-query algorithm uses a different block existence test.

The finite comparison maps, padding inverse and neighbors are checked in Lean. The degree accounting, word assembly, divisibility proof and algorithmic scope are established by the arguments above. [Finite replay of the bit formulas, degree checks and both directions](check-streamed-cubic-comparison.py)
