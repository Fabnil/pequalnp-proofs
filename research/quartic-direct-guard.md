# An obstruction to coupling direct trace rejection with quadratic shifts

A degree-four ordered decoder cannot combine a direct low-bit latch for the trace polynomial
$Q=r_1a_1b_1+r_2a_2b_2$ with an ordinary quadratic work-register left shift, even when the shift can use all six challenge and trace bits to choose its behavior on unused work states. The shift must preserve order on the full raw chain and double values in the lowest work quarter. It may use arbitrary ordered behavior elsewhere. The proof applies to a family of larger trace polynomials whenever a restriction of their homogeneous cubic part gives these two disjoint products. It also gives a degree-three obstruction for a direct quadratic trace latch of polar rank at least four.

## Any direct latch constrains the arithmetic fibres

Write one input numeric state as $2x+b$, where $b$ is its lowest bit, and write the output as $2A_t(x)+B_t(x,b)$ in the arithmetic phases. Thus the upper register there is independent of $b$. Its value and the last output bit can both depend on the clock. Let

\[
c_t(x)=B_t(x,1)+B_t(x,0)
\]

over $\mathbb F_2$. When it equals one, order forces the lower output at the pair $2x,2x+1$ to increase from zero to one. An upper fibre of $A_t$ contains at most one such $x$. Indeed, two marked inputs $x<y$ in that fibre would take the lower bit from one at $2x+1$ to zero at $2y$, with the same upper output.

Suppose the degree of the whole decoder is at most $D$ and $b\prod_{i\in J}t_i$ is a monomial of the last output, with $|J|=D-1$. Taking the difference in $b$ leaves degree at most $D-1$. Hence the coefficient of $\prod_{i\in J}t_i$ in $c$ is independent of $x$ and of every clock bit outside $J$. At any fixed setting of those other clock bits, for every $x$ the value $c_t(x)$ is one at an odd number of addresses in the $J$ cube. In particular it is one at least once. For every subset $S$ of upper input states this implies

\[
|S|\ \leq\ \sum_{t\in\{0,1\}^J}|A_t(S)|.
\]

Each pair $(t,A_t(x))$ can serve at most one $x$. In particular a common collision set, on which each $A_t$ is constant with its own value, has size at most $2^{D-1}$. At degree four a full clock block with the same saturation fibre of size nine already contradicts the direct cubic latch. The argument applies with any extra off-code behavior that respects the raw numerical order.

At the level of monotone letter tables this family of inequalities is exact for a prescribed top coefficient. Use the bipartite graph from upper inputs $x$ to pairs $(t,A_t(x))$. The inequalities are Hall's condition for matching every $x$. In each matched upper fibre set the lower outputs to zero before the matched raw pair and one after it, and increase from zero to one at the matched pair. In each unmatched fibre set the lower outputs to zero. This yields ordered letter tables and each $c_t(x)$ is one at exactly one clock address in its cube. Other degree requirements on the tables are independent of this matching criterion.

The same capacity argument allows several output bits below a common plateau. Suppose for each $t$ and all considered input pairs the output prefix is fixed and the chosen latch row is among the last $q$ output bits. Each pair whose latch changes gives a distinct strictly positive step along the ordered $q$-bit suffix. Consequently a common collision set now has size at most $2^{D-1}(2^q-1)$. In a work register of $n$ bits, permitting a constant number of additional low output rows still cannot accommodate a plateau of size $2^{n-1}$ as $n$ grows.

## A quadratic left shift has two nearly constant quarters

Let the upper register have $N=4A$ states, where $A=2^k$. Consider any ordered letter $L:[0,N)\to[0,N)$ of state degree at most two. Assume $L(x)=2x$ for $0\leq x<A$. Represent $x$ by its two highest bits $q$ and its $k$ remaining bits. On the bottom quarter the letter is affine in the low bits. All pure quadratic monomials in the low bits therefore have zero coefficients on the entire raw cube. On each of the four quarters the letter is affine in its low bits.

The coefficient of the least significant input bit in the output bit of weight two equals one on the bottom quarter. Across the four quarters this coefficient is an affine function of their two high bits. Its parity is even, so at least one other quarter has that coefficient one.

To bound the span of such another quarter, consider its affine order-preserving map on the low bits. For each nonzero input column let the pivot be its highest nonzero output position. The output at that pivot must equal the corresponding input bit everywhere. Flipping that input bit from zero to one must increase the numeric output for every fixed value of other input bits. The pivot is its most significant change, which proves the claim and gives distinct pivots. When the lowest input column is nonzero, all higher columns are nonzero. A higher zero column would give equal images of zero and its unit word, with the lowest unit word strictly between those images. Comparing the unit words also shows that the pivots increase with the significance of their input bits. In the second quarter identified above the lowest pivot has weight at least two. Projecting away just the lowest output bit keeps all pivots, so this projection has $A$ distinct images. Its unprojected span is at least $2A-3$. The bottom span is $2A-2$.

The sum of the spans within the four quarters is at most $4A-1$, by global order. The two other quarters therefore have total span at most four and at most five image values each. This conclusion holds for each possible clock setting, even if the quarter with larger span changes with the clock.

## Challenge-dependent shifts and their cubic guard

Let $D\in\{3,4\}$ and $A>5\cdot 2^{D-1}$. Assume that at a fixed arithmetic phase, for every $t$ in the entire raw parameter cube, the work map $A_t$ satisfies the quadratic left-shift hypotheses above. Other phases may use different ordered maps. On either small-rank quarter at any given $t$, the support of $c_t$ has at most five points by the fibre bound. A nonzero polynomial of degree at most $D-1$ on $k$ Boolean variables has support at least $2^{k-D+1}$. To see this, fix the variables outside a maximum-degree monomial in every possible way. Each resulting cube on those monomial variables has nonzero top coefficient, and therefore at least one nonzero point. The support bound and the size hypothesis force $c_t$ to vanish throughout each of the two small-rank quarters.

Choose one fixed raw input in each of the three quarters above the bottom, and denote its flag differences by $c_1(t),c_2(t),c_3(t)$. At each address at most one equals one. All have degree at most $D-1$. Their homogeneous degree-$(D-1)$ part $C$ is identical, since it is independent of the work state and phase by the joint degree bound. If a different phase directly latches $b(1+Q(t))$, the same $C$ is the leading part of $Q$.

Put $U=c_1+c_2$ and $V=c_1+c_3$. Both have degree at most $D-2$. Pairwise disjointness gives

\[
c_1=UV,\qquad c_2=U(1+V),\qquad c_3=(1+U)V.
\]

At degree three $U,V$ are affine, so $C$ is a product of two linear forms in the exterior algebra and has polar rank at most two. This excludes a quadratic trace latch of polar rank at least four.

At degree four $U,V$ are quadratic and the quartic part of $UV$ vanishes. View their homogeneous quadratic parts as alternating two-forms $u,v$. Top-degree multiplication in the Boolean algebra is exterior multiplication, since squares drop degree. Thus $u\wedge v=0$.

If $u$ has polar rank at least six, write it in symplectic pairs. Any coefficient of $v$ that does not occupy a whole pair is zero, by taking its wedge coefficient with a third pair disjoint from those of its two coordinates. Wedge coefficients on two whole pairs then force all whole-pair coefficients of $v$ equal. Thus $v=0$ or $v=u$. The same applies with the two forms exchanged. If one is zero the cubic part of $UV$ has a linear exterior factor. If they are equal, $V=U+\ell$ for an affine $\ell$, and $UV=U+U\ell$ in the Boolean algebra, so again the cubic part has a linear exterior factor.

In the remaining case both forms are nonzero with rank at most four. They lie in a common subspace $E$ of dimension at most four. For rank two, write $u=e_1\wedge e_2$. Every term of $v$ contains one of these two directions, so $v=e_1\wedge a+e_2\wedge b$. For rank four, let $E$ be the four-dimensional support of $u$ and choose a complement. A component of $v$ with both factors in the complement would give a nonzero component of $u\wedge v$ with two complement factors. A component with one factor in the complement would also give a nonzero contribution, since $u\wedge(-)$ is an isomorphism from $E$ onto $\Lambda^3 E$. Thus $v$ is supported in $E$.

The cubic part of $UV$ has a part in $\Lambda^3 E$ and terms $u\wedge\ell_V+v\wedge\ell_U$ for at most two additional linear forms. On the annihilator of $E$, it follows that contraction in any two directions vanishes, and that the wedge of the two single contractions also vanishes.

Now take $C$ to be the sum of the volume forms of two independent three-dimensional spaces $X,Y$. It has no linear exterior factor, because wedging any nonzero linear form with $C$ gives a nonzero component of bidegree $(1,3)$ or $(3,1)$. Its contraction map on $(X\oplus Y)^*$ is injective. Restrict to these six independent coordinates first if the clock has more variables. The subspace $E$ must then have dimension four, since $C$ uses all six directions and there are at most two additional linear forms. Its annihilator $K$ is a two-plane. If double contraction with $C$ vanishes on $K$, the projection of $K$ to each of $X^*,Y^*$ has dimension at most one. Contraction of a three-dimensional volume form by two independent vectors is nonzero, and the contributions from the two spaces lie in different summands. Therefore $K$ contains a nonzero direction from $X^*$ and one from $Y^*$. Their single contractions are nonzero two-forms supported on the respective independent spaces, whose wedge is nonzero. This contradicts the other contraction condition. In particular neither $Q=r_1a_1b_1+r_2a_2b_2$ nor a cubic admitting this leading restriction can be supplied by the direct latch.

## A single cubic monomial is possible

The obstruction depends on the cubic, even with the exact quadratic shift hypothesis. For clock bits $(a,b,c)$, let $j=1$ when $a=0$, $j=2$ when $(a,b)=(1,0)$ and $j=3$ when $(a,b)=(1,1)$. Here the original lowest input flag is a separate bit. For $x=qA+v$ with $0\leq v<A$, use the upper letter

\[
L_j(x)=
\begin{cases}
2v & q=0,\\
2A-1 & 0<q<j,\\
2A+2v & q=j,\\
4A-1 & q>j.
\end{cases}
\]

Every letter is ordered and doubles the bottom quarter. The coefficient of each varying low input bit is the indicator of $\{0,j\}$, affine in the two high work bits and with coefficients of degree at most two in $(a,b)$. All other terms depend on those four high-work and clock bits alone. The upper update thus has joint degree at most four, and state degree at most two.

For quarters 1, 2 and 3 respectively, retain the flag only at the singleton clock points $000,100,110$. In quarter 0 retain it at their union. Outside these cases set the flag to zero. Each of the four retention functions has the cubic monomial $abc$. The retention selector is affine in the two work quarter bits because the xor of the four clock functions is zero. Its nonconstant quarter coefficients are differences of functions having the same cubic part and thus have degree at most two. After multiplication by the flag the output has joint degree at most four. Retention occurs only in the injective quarters at every address, and plateaus receive a constant low bit, so the full update is ordered. On the bottom quarter its latch is exactly the flag times the indicator of those three clock points.

## An arbitrary trace cubic is possible with a cubic shift

Raising the state degree of the work letter itself to three also removes the obstruction for one left shift. For even $A$, use

\[
\widehat L(x)=
\begin{cases}
2x&x<A,\\
2A+\lfloor(x-A)/2\rfloor&x\geq A.
\end{cases}
\]

It is ordered and preserves the full $4A$-state chain. Each quarter has affine coordinate functions in the low bits. The affine coefficients can be arbitrary Boolean functions of the two quarter bits, so its state degree is at most three. Its only nontrivial fibres are even-odd consecutive pairs in the upper region. With $d$ the lowest input bit of the work register and $b$ the separate low flag, set

\[
B_t(x,b)=b(1+Q(t)+d)+d(1+Q(t)).
\]

This has joint degree at most four for any cubic $Q$. On a compressed work pair the four low outputs in raw order are $(0,1,1,1)$ for $Q=0$ and $(0,0,0,1)$ for $Q=1$. The combined update preserves the full numerical order. On even work states in the lowest quarter it doubles the work and performs exactly the direct latch $b(1+Q)$. The same low output combines with the right shift $x\mapsto \lfloor x/2\rfloor$ or the identity, because their fibres are even-odd pairs or singletons. The remaining issue is choosing this cubic work letter within a complete clock schedule and preserving order in the carry and copy phases.

In the usual gate-trace encoding a gate $a_i b_i=o_i$ contributes $(r_i+r_0)(a_i b_i+o_i)$. If two gates have four independent raw input wires, fix $r_0$ and the other challenge coordinates to zero. The cubic part then has precisely the two forbidden products. This restriction concerns the full raw clock cube, whose bits remain independent even at proposed traces that fail verification.

The known degree-five compiler writes the trace test to a fresh row and reads it in a subsequent letter. An arithmetic pipeline that moves the low flag into the upper work register during a shift also falls outside the fibre hypothesis. These two interfaces remain available for a smaller joint degree. [Degree-five compilation](./joint-degree-five-pspace.md)

Lean checks the fibre inequality, the projected span and quarter budget, the disjoint-channel identities, and global order for both examples. The Boolean-degree and exterior-algebra arguments are as above. A separate finite replay checks both exact degree-four constructions for work registers up to eight bits and all pairs of independent directions in the six-dimensional two-triple argument. [Lean](DirectGuardCapacity.lean) · [Axiom audit](direct-guard-capacity-audit.log) · [Replay](check-direct-guard.py) · [Replay output](direct-guard-replay.log)

## Selecting the transfer layer cannot by itself provide the target stream

The [independent push/pop schedule](./streamed-cubic-comparison.md) has a stronger simultaneous bound that also allows target-dependent readout addresses. From an aligned empty start, every completed aligned block is empty at its end. Let $r=D(\lceil\log_2(H+1)\rceil+1)$ as in that result, where $H$ bounds height. Any stack at any later clock address is determined by the three selector functions restricted to the current low $r$-bit cube and the offset inside that cube. Even when the time address and its high prefix are supplied as arbitrary functions of the target parameter, this gives at most

\[
2^{\,r+3\sum_{j=0}^{\min(D,r)}\binom rj}
\]

possible stacks. If the degree bound is joint in the target parameters and time, the summation stops at $D-1$, since all highest low-degree coefficients are common to every restriction. The argument also works for a shorter clock cube by using all its bits as the low cube. For fixed $D$ and polynomial $H$ these bounds are subexponential in the number of bits to be streamed. A compiler with state-independent stack commands therefore cannot obtain all target strings just by letting the transfer choose its clock address.
