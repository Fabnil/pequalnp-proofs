# A quadratic-signature obstruction to cubic shift and carry scheduling

A single joint-cubic ordered decoder cannot supply a saturated left shift, an ordinary right shift, and the standard upward carry cell, irrespective of which raw clock addresses select them. The obstruction still holds when low guard rows are replaced, as in the quartic packet. It comes from a missing ordered letter at a fourth address forced by affine dependence of the state-quadratic coefficients on the clock.

Number input and output bits from zero, starting at the least significant bit. Fix $p\geq1$ and $q\geq2$, and let $n=p+2+q$. The carry plane is $A=x_{p+1}$, $B=x_p$, and there are $p$ lower tail bits and $q$ bits above the plane. Write $h=x_{n-1}$ for the highest input bit, and use Boolean polynomials over $\mathbb F_2$. Define the following maps on the numerical $n$-bit chain.

* $L(x)=\min(2x,2^n-1)$ is the saturated left shift. Its row zero is $h$, and its row $i\geq1$ is $h+(1+h)x_{i-1}$.
* $R(x)=\lfloor x/2\rfloor$ is the right shift. Its rows are affine.
* $C$ keeps the $q$ upper bits, writes $(AB,A+B)$ in the carry plane, and writes $(1+B)x_i$ in each tail row $i<p$.

The carry cell is nondecreasing. For any fixed upper prefix, the four input planes $00,01,10,11$ map to $00,01,01,10$. In the equal output plane $01$, the lower input plane $01$ clears the tail, and the higher input plane $10$ keeps it.

For a state letter $F$, let $J_F$ be its vector of homogeneous quadratic state coefficients in the unique multilinear Boolean polynomial. There is no nondecreasing quadratic $D$ on the raw $n$-bit chain with

\[
J_D=J_L+J_C.
\]

## The saturated fibre cannot accommodate the carry rows

Consider the $q$ upper output rows of $D$. Their XOR derivative in $A$ is $v+h e_0$ for a constant vector $v$, where $e_0$ is the lowest retained output unit vector. This follows from the state-quadratic signature since the only such contribution in these rows from $A$ is $hA$, in row $p+2$ of $L$. The projected shift classification then gives one entire input half $h=h_0$ with constant upper output. In that half the outputs have at most $4\cdot2^p$ distinct values, and comparing outputs is equivalent to comparing their lowest $p+2$ bits. [Projected shift classification](./shift-slot-rigidity.md)

In that input half, the derivative in the lowest tail bit $x_0$, restricted to the lowest $p+2$ output rows, has the form $v'+B e_0$, using $e_0$ now for the lowest raw output unit. The $h x_0$ term from $L$ is constant in this derivative because $h$ is fixed, and $B x_0$ in the lowest row of $C$ gives the $B e_0$ term. Choose a value $b$ of $B$ for which this vector is nonzero. The same choice works for all upper input prefixes, both values of $A$, and all values of the other tail bits.

For each upper input prefix in the chosen half and each $A$, take every raw input with $B=b$ in increasing tail order. On every successive even/odd pair within a slice, the highest changing output bit must go from zero to one by raw order. The position of that bit is common to all slices because the derivative vector is common. Its value on each selected input therefore equals the parity of the tail. Every slice has even length $T=2^p$, so this one output bit alternates throughout the complete list of selected inputs. All consecutive outputs on that list are consequently distinct and strictly increasing. There are $2^qT$ selected inputs. If $q\geq3$, this exceeds the capacity $4T$ of the fibre.

For $q=2$, the selected $4T$ outputs must exhaust the fibre in order. Let $u$ denote the other upper input bit in the fixed $h$ half. The lower output word at $(u,A,b,t)$ is exactly $(2u+A)T+t$ for $0\leq t<T$. Its highest bit is $u$. Meanwhile, the XOR derivative of the output row $p+1$ in $B$ throughout the fixed $h$ half must be $A+c$ for a fixed $c\in\mathbb F_2$. Indeed the relevant signature terms are $hB$ from $L$ and $AB$ from $C$. Hence switching to the unselected value of $B$ gives highest lower output bit $u+A+c$.

At $(u,A)=(0,0)$ any unselected input comes before the first selected input with $(u,A)=(0,1)$, which has lower output $T$. Its highest lower output bit is therefore zero, forcing $c=0$. If $b=0$, an unselected input at $(u,A)=(1,1)$ comes after the last selected input, whose lower output is $4T-1$. It must stay at that maximum, but the required bit is $1+1+0=0$. If $b=1$, an unselected input at $(u,A)=(0,1)$ comes before the first selected input for that pair, whose lower output is $T$. Its highest lower bit must be zero, but the required bit is $0+1+0=1$. This rules out the last case.

## Consequence for joint degree three

Let every output of $P(x,t)$ have joint degree at most three in the $n$ state bits and any number of raw clock bits. Assume $P(\cdot,t)$ is ordered at every raw clock address. Every pure state-cubic coefficient of $P(\cdot,t)$ is independent of $t$. Every state-quadratic coefficient is affine in $t$. If there are raw addresses $\lambda,\mu,\nu$ whose letters have state degree at most two and quadratic signatures $J_L,0,J_C$, respectively, then all pure state cubics vanish and

\[
J_{P(\cdot,\lambda+\mu+\nu)}=J_L+J_C.
\]

The sum is bitwise XOR of the *raw addresses*. Its letter is quadratic and ordered, contradicting the theorem. The schedule can have arbitrary intervening steps and arbitrary address encoding. The same proof requires order only at the three stated addresses and their XOR. Reflection of any of the three selected letters preserves its quadratic signature, as does adding any affine state correction.

In the [quartic packet](./quartic-guarded-up.md) the rows at positions at least three of $L',R',C'$ agree with the corresponding rows of $L,R,C$. Fix the bottom three input bits to zero and discard the bottom three output rows. The remaining letters are the same shifts and carry on the compressed chain, with $p-3\geq1$ tail bits and the same $q\geq2$ bits above their carry plane. This restriction preserves order and does not increase joint degree. Thus no jointly cubic decoder can implement the published upper rows of those three slots on the full raw state chain. A construction that only agrees on canonical inputs, or changes the upper implementations of the arithmetic, is outside this obstruction.

## Restricting order to legal clock addresses

Suppose only the letters in a binary interval of $k\geq1$ clock bits must preserve order. There are at most $2k-1$ disjoint consecutive packets in that interval that each contain all three required signatures. Decompose the legal interval into at most $2k$ disjoint aligned binary intervals. The binary interval tree has at most two partly covered nodes at each level, each with at most one wholly covered child to add to the decomposition. A single wholly covered root also meets the bound. The three slots of a packet cannot lie in one aligned interval, since the XOR of three addresses with the same high prefix retains that prefix and would be legal. Each packet containing the three signatures must therefore cross one of the internal boundaries, and disjoint packets cross distinct boundaries. This excludes the repeated arithmetic scan whenever it needs more than $2k-1$ packets, including exponential scans with $k$-bit addresses.

Lean verifies the alternating-output capacity bound, the identity in the equality case, and both endpoint contradictions for $q=2$. The identification of derivatives and the affine dependence of the clock coefficients are proved above. [Lean](./CubicCarryScheduleObstruction.lean) · [Axiom audit](./cubic-carry-schedule-obstruction-audit.log)
