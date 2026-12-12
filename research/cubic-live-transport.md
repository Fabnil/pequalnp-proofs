# A densely scheduled cubic increment on an ordered binary chain

A single jointly cubic decoder can add a supplied bit to a binary work register through a padded, power-of-two block. Every transition is ordered on the whole numerical binary chain. The work register has polynomial physical width in its number of logical values. An additional lowest raw bit can carry a fresh cubic Boolean polynomial in the clock to the next block.

The packet uses two spatially quadratic letters. Its right phase performs one special leading step, followed by an ordinary carry sweep. The special step is chosen by the highest state bit and shares its quadratic state coefficients with the ordinary carry letter. The carry sweep restores the high sentinel through the extra carry position at an overflow boundary. This gives a repeatable code and a dense schedule with one raw phase bit.

## Registers and two letters

Let $p\geq2$ be a power of two, $k=p-1$, $m=2^k$, and $N=2^{2p+1}=8m^2$. The numerical work register is $X\in\{0,\ldots,N-1\}$. A compact work value is encoded as $X=2m+r$ for $0\leq r<m$. Optionally attach a lowest raw bit $b$, so the physical state is $2X+b$. Let $h$ be the highest bit of $X$. The expanded carry frame of any $X$ is

\[
X=2mV+mB+T,\qquad B\in\{0,1\},\quad 0\le T<m,\quad A=V\bmod2.
\]

Here $h=1$ precisely when $V\geq2m$. Number bits starting from zero at the bottom of $X$. The left letter writes work $L_b(X)=\min(2X+b,N-1)$. The rows above zero are those of the ordinary saturated left shift, and row zero is $h+(1+h)b$ over $\mathbb F_2$. This is nondecreasing as a function of the full input $2X+b$.

For the right letter, first consider the ordinary fused carry and right shift $F$. In frame notation it writes

\[
V'=\lfloor V/2\rfloor,\qquad B'=AB,\qquad
T'=\tfrac m2(A\mathbin{\oplus}B)+(1-B)\lfloor T/2\rfloor.
\]

The carry-before-shift operation preserves the upper input prefix above $A,B$, writes $(AB,A\oplus B)$ on the pair, and gates every lower row by $1+B$. The four input pairs $00,01,10,11$ have output pair $00,01,01,10$. At the only shared output pair, the earlier block has tail zero and the later block preserves its tail. Thus the carry-before-shift and the fused $F$ are ordered. Its spatially quadratic rows are $AB$ at position $k$ and $(1+B)x_{i+1}$ at each position $i<k-1$. Row $k-1$ is $A+B$, and all higher rows are affine.

On the upper half $h=1$ define a preliminary step $D$ by

\[
V'=V-m,\qquad B'=A\lor B,\qquad
T'=\tfrac m2 B+(1-B)\lfloor T/2\rfloor.
\]

Write $V=2m+mg+u$ with $g\in\{0,1\}$ and $0\leq u<m$ in that half. Its output word has high pair $(g,1-g)$ and the unchanged low word $u$. This supplies affine formulas for every row of its word, on the full raw cube even though the step is used only for $h=1$. The output carry has the same homogeneous quadratic term $AB$ as in $F$. Row $k-1$ is $B$, and lower rows are those of $F$. The complete polynomial difference $D+F$ is therefore affine.

Use $H=F+h(D+F)$. Each row has state degree at most two. On $h=1$, $D$ preserves order between different $V$ values because it translates them by $-m$. Within a fixed $V$, the $B=0$ block gives new tail at most $m/2-1$, and the $B=1$ block gives tail $m/2$ and a weakly higher new carry. Across the two halves, $F$ on $h=0$ has new upper word at most $m-1$, and $D$ on $h=1$ has new upper word at least $m$. These comparisons prove full raw order of $H$, including all unused work codes.

A single raw phase bit $s$ chooses $L_b$ or $H$, so each work output has joint degree at most three. Both phases can set the lowest raw output bit to the same state-independent bit $Q$ of joint clock degree at most three. For any fixed clock address, ordering the work outputs orders the full outputs since the lowest output bit is then constant. Only the left phase reads the old $b$.

## Exact action of a full block

Use $p$ left letters followed by $p$ right letters. The $p$ positions in each phase are indexed by the low $\log_2 p$ clock bits. Let $b$ denote the *entering* scratch bit of this block, and let $e=(r\bmod2)\lor b$. Assume $r+e<m$.

No left call saturates. The compact input $X=2m+r$ satisfies $X+1\leq3m$, and after $i<p$ unsaturated left steps its value is at most $2^i(X+1)-1\leq3m^2-1$, below the highest input bit. The $p$-th output has frame $V=X$, $B=b$, and some tail $T<m$. This follows by chronological bit append, since $2^p=2m$ and the first appended bit becomes its carry tap. The other $p-1$ appended bits can be arbitrary.

The first right letter is $D$, since $X\geq2m$ in its word field. It writes word $m+r$ and carry $e$. Now $m+r<2m$, so all remaining $k=p-1$ right letters are $F$. The raw value at the end of the block is $2m+r+e$, again compact.

For the last calculation, put $W=m(V+B)+(1-B)T$. One $F$ step divides $V$ and $W$ by two with floor. In fact $V'+B'=\lfloor(V+B)/2\rfloor$. If $B'=1$, then $A=B=1$ and the emitted tail is zero. The remaining tail identity follows by splitting the quotient and parity of $V+B$. After $k$ steps, the word is $1$ and $W=m+r+e<2m$. The carry must be zero, since otherwise $W\geq2m$. Its tail is $r+e$ and its raw code is $2m+r+e$. The extra carry place restores the constant compact sentinel rather than dropping another work bit.

Thus two successive blocks supplied the same bit $b$ implement

\[
2m+2w\longmapsto 2m+2(w+b),\qquad 2(w+b)<m.
\]

When $b=0$, the residual stays even and never moves. When $b=1$, the first block adds one and the resulting odd residual causes the second block to add one. The effect holds for arbitrary intermediate scratch values within the two blocks. If a time word supplies $Q$ constantly on each pair of blocks and initializes scratch to zero, the bits actually consumed by successive blocks are the supplied pair sequence delayed by one block. A last pair of colour zero makes the initial zero and the omitted last bit immaterial. This uses no statewise gate multiplying the cubic $Q$.

The full physical width with scratch is $2N=2^{2p+2}$. Taking the least power of two $p$ for which $m$ exceeds twice the largest desired encoded work value plus two gives width polynomial in the number of work values. The pure clock feedback can vary across blocks of one dense binary word. A compiler for guarded target-specific moves still needs to compute its incoming choice of $b$ from the trajectory and the clock, rather than supply it as an independent clock value.

For explicit state-independent $Q$, the packet-boundary trajectory under the compact promise can be evaluated deterministically in time polynomial in $m$ and the description size. At an odd residual the next block advances automatically. At an even residual, find the first subsequent block whose entering scratch bit is one. Substitute all ones for the lower address bits of the previous block's last slot. Decompose the possible previous block indices into aligned binary subcubes and restrict the resulting polynomial to each in order. A subcube contains a one exactly when the restricted multilinear polynomial has a nonzero coefficient. Repeatedly split the first such subcube and keep its first nonzero child to obtain the first required index. There are at most $m$ jumps because each jump strictly increases the residual.

Lean checks the numeric carry recurrence, the overflow sweep, the exact full scratch block, order of the right phase, and the equal-bit pair identity. The Boolean polynomial degree and its clock assembly are proved above. The replay checks complete raw order for $p=2,4,8$, all admissible compact inputs and scratch tapes at those widths, a joint-cubic ANF with a cubic fresh bit for $p=2,4$, and the delayed pair count. [Lean](./CubicLiveTransport.lean) · [Axiom audit](./cubic-live-transport-audit.log) · [Replay](./check-cubic-live-transport.py) · [Replay output](./cubic-live-transport-replay.log)
