# A quartic comparator with a sparsely advancing program prefix

The [streamed comparator](./streamed-cubic-comparison.md#two-ordered-comparison-letters) can read its forward and backward comparison bits from a moving program prefix at joint degree four. The update is nondecreasing on the complete numerical binary chain, including program words outside the tape encoding. Program prefixes in the active quarter double exactly. The upper program half has fibers of size two, so it can absorb the unused raw states without saturating an entire program range. The comparison schedule is stored in the program rather than given by a high-degree clock selector.

## One ordered companion cancels every cubic row

Write $G,H$ for the high work guard bits, with $H$ the bit denoted $J$ in the original comparison, and let $V$ be the payload with top bit $P$. Write $L=G+H$, $T=G+b$, $M=1+T$, $B=R_{G+L}(V)$ and $S=S_d(V)$. Here $R_a$ shifts the payload right and inserts $a$ at the top, and $S_d$ shifts left and inserts $d$ at the bottom. The supplied comparison bit is $b$, and $d$ is the padding bit. Arithmetic on bits is over $\mathbb F_2$. Let $F_b$ and $I_b$ denote the original forward and backward maps.

Define the helper $J_b$ by retaining only the highest output of $F_b$ and setting every other output bit to zero. It is globally nondecreasing since the highest output of an ordered map is nondecreasing. Then $J_b+F_b+I_b$ has **joint degree at most two** in work, $b$ and $d$. Its first row equals the first row of $I_b$, namely $G+LT$. The second row of $F_b+I_b$ simplifies to $(L+T)(P+G)$. The payload row vector of that sum simplifies to

\[
T(B+V)+L(V+R_G(V))+(L+T)(S+V).
\]

For the last two identities, use $LM+L=LT$ and $LM+(1+L)T=L+T$ in the original bit formulas. Every displayed factor outside a product is affine. This cancellation includes the mixed monomials with the comparison and padding bits. [Original numerical and inverse laws in Lean](./StreamedCubicComparison.lean)

## The ordered program and work update

Let the program field have $s\geq3$ bits, let $M_0=2^{s-2}$ and write $u$ for its numerical value. Its highest bit is $h$. The program update is

\[
\Phi(u)=
\begin{cases}
2u & u<M_0,\\
u+M_0 & M_0\leq u<2M_0,\\
3M_0+\lfloor(u-2M_0)/2\rfloor & u\geq2M_0 .
\end{cases}
\]

The three ranges are disjoint and in the stated order. The first two branches are injective. In the third branch the two members of each fiber are an even input and the following odd input. After fixing the two highest input bits, each output bit of $\Phi$ is affine in the others, so it has degree at most three.

Fix two affine taps. The comparison bit $b$ can be any affine function of the raw program and clock bits. The forward-mode bit is $\gamma=u_0+\lambda$, where $u_0$ is the lowest program bit and the affine tap $\lambda$ is independent of $u_0$. With program row $\Phi$, use the following work output:

\[
(1+h)I_b+\gamma(F_b+I_b)
 +h\gamma(J_b+F_b+I_b)+h(1+\gamma)u_0\boldsymbol{1}.
\]

Here $\boldsymbol 1$ is the largest raw work value. The first two terms have degree at most four, the third has degree at most four by the companion identity, and the last has degree at most three. Substitution of the affine taps preserves these bounds.

On $h=0$ the update uses $F_b$ when $\gamma=1$ and $I_b$ when $\gamma=0$. The program is injective there, so different inputs lie in distinct ordered output program blocks. On $h=1$ the update uses $J_b$ when $\gamma=1$. Otherwise the output work is zero for an even $u$ and the largest raw work value for an odd $u$. In a shared program fiber $\lambda$ is the same on its even and odd members, so exactly one uses $J_b$. If it is the odd member, the even member sends every work value to zero. If it is the even member, the odd member sends every work value to the maximum. This checks order between the two raw blocks even if the comparison bit itself differs between them. Inside every raw program block the work map is ordered. [Lean checks of the prefix fibers and combined order](SparseProgramComparator.lean)

## Supply both streams with a linear number of program bits

For $r$ forward comparisons and $r$ backward comparisons put $m=2r$. Take $s=3m+3$. Reserve two independent windows in the initial program, at bit positions $1,\ldots,m$ and $m+1,\ldots,2m$, with positions counted from zero. In the first window, write the forward comparison bits followed by their reverse, in decreasing order of position. In the second window write $r$ ones followed by $r$ zeros, also in decreasing order. All other program bits are zero. Read $b$ at position $m$ and $\lambda$ at position $2m$.

At step $i<m$, each tape bit read comes from the corresponding initial tap position minus $i$. The lowest program bit stays zero, including on entry. The highest possible nonzero program bit at or before the end lies at position $3m$. Both top program bits, at positions $3m+1$ and $3m+2$, therefore stay zero. The exact program update at every step is doubling, and $\gamma=\lambda$ throughout. Thus the two streams produce the specified forward letters and then the specified backward letters, with no clock test at their junction. The width contribution of the program is $2^{6r+3}$. In the comparison application $r$ is logarithmic in the logical width, so this remains a polynomial factor.

Every bit of the initial program encoding is a constant or a direct copy of a target bit. An affine ordered map can load that encoding from a separate padded boundary convention. With $w$ raw work bits and $s$ trailing zero bits at that boundary, map the full raw word $x$ to $2^w u(t)+\lfloor x/2^s\rfloor$. This inserts the desired program at fixed clock target $t$ and puts the old work in the suffix. The following comparison word can run with that same work suffix. A complete guarded-move packet still needs a transfer between the passes and an integrated update at its outer boundary. Neither is part of the combined two-mode letter above.

The earlier [fixed-configuration obstruction](./comparator-phase-obstruction.md) is avoided here because the raw program code depends on the target. The [whole-half doubling obstruction](./program-saturation-obstruction.md) is avoided because the active doubling is confined to one quarter and the upper branch has precisely two inputs per program output.

Lean checks the exact two-point fibers, full numerical order for the combined update, and the repeated doubling formula under the active-range bound. The ANF identity and the two tape windows are proved above. The replay checks full raw order and joint degree for program widths three through seven and payload widths one through four. Its comparison tap can differ within an upper fiber. It also checks both padding directions, the exact tape and active buffer at each step, and the recovered work state in 1,688 forward-and-backward runs up to twelve compared bits. [Axiom audit](sparse-program-comparator-audit.log) · [Replay](check-sparse-program-comparator.py) · [Replay output](sparse-program-comparator-replay.log)
