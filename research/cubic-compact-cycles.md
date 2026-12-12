# Repeated candidate cycles on the dense cubic packet

The [stateful packet](./cubic-stateful-latch.md) takes a compact boundary $(w,v,b)$, where $v$ is a retained flag and $b$ is the incoming scratch. One block with mode $\mu$ writes work register $2m+2w+\mu+vb$. Equivalently,

\[
w'=w+\mu vb,\qquad v'=\mu\mathbin{\oplus}vb.
\]

Only the scratch present at the first left slot is consumed in this formula. A scratch bit written at the last right slot is the scratch for the next block.

## A full repeated schedule

Let each candidate $a$ supply a single cubic clock bit $G(a)$. A fixed linear form $\ell$ of the supported work address bits may be added to it. The input candidate is accepted precisely when $G(a)+\ell(w)=1$. Use four whole packet blocks under two raw mode address bits $u_1,u_0$. Set $\mu=1+u_1+u_0$, giving mode sequence $1,0,0,1$. At every micro-address of that candidate write scratch

\[
G(a)+(1+h)(1+B)\sum_{j=2}^{k-1}\lambda_j x_j,
\]

with the fixed coefficients chosen so that the summand reads $\ell(w')$ at the last right slot. The state variables $h,B,x_j$ are those of the raw carry frame. As in the latch construction, this bit is constant on each work fibre. In the left phase it vanishes on the saturated inputs and at the last active input, and the other active inputs have distinct work outputs. In the lower right half it is the indicated linear form of the work output, and in the upper right half it is zero. The work decoder is unchanged. The joint degree remains at most three, including substitution of the affine formula for $\mu$.

The invariant at each candidate boundary is $vb=0$. The first block therefore keeps work fixed, sets $v=1$, and writes the current candidate bit $g=G(a)+\ell(w)$ to scratch. The two validation blocks use that same bit, leave work fixed, and set $v=g$. The final block uses $b=g$ and writes

\[
(w',v',b')=(w+g,\,1-g,\,G(a)+\ell(w+g)).
\]

If $g=1$ the new flag is zero. If $g=0$ the work address has not changed, so the new scratch is zero. In either case the invariant holds. Thus no special terminal address is needed between candidates. This is a single dense binary clock with candidate bits, the two mode bits and the existing low micro-slot bits. Starting with flag and scratch zero works. The exact formula applies for trajectories staying in the compact range of the packet.

Two separate tests also fit this layout when the first $C_0(a)$ is affine and the second $C_1(a)$ is quadratic. Write scratch $C_0,C_1,C_1,0$ in the four slots using

\[
(1+u_1)(1+u_0)C_0+(u_1+u_0)C_1.
\]

The first two validation inputs are $C_0$ and $C_1$, and the execution input is $C_1$. Work advances exactly when both tests pass. The last scratch zero reestablishes the boundary invariant. This version does not add the work tap.

## Two arbitrary quadratic constraints through all eight challenges

Suppose a candidate has two arbitrary quadratic Boolean equations $P_1(a)=P_2(a)=0$. Use three raw challenge bits $(r_2,r_1,r_0)$, one block per challenge. Choose

\[
\begin{aligned}
\mu(r)&=1+r_2+r_0,\\
Q(a,r)&=(r_1+r_0)P_1(a)+(r_2+r_0)P_2(a),\\
d(r)&=r_0+r_1+r_2+r_0r_1+r_0r_2+r_1r_2.
\end{aligned}
\]

Write scratch $Q+d$ at every micro-address. The mode is affine and the new scratch is state-independent and joint cubic. At challenge $7$ the scratch is zero, which also initializes the next candidate. Start the first candidate with scratch zero. There are no clipped phases.

| Challenge | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Mode | 1 | 0 | 1 | 0 | 0 | 1 | 0 | 1 |
| Scratch written | 0 | $1+P_1+P_2$ | $1+P_1$ | $1+P_2$ | $1+P_2$ | $1+P_1$ | $1+P_1+P_2$ | 0 |

Block $0$ sets the flag to one without moving work. Block $1$ consumes the zero from block $0$ and clears the flag. Block $2$ therefore cannot move work and sets the flag to one. Blocks $3,4,5$ consume $1+P_1,1+P_2,1+P_2$. Thus block $5$ advances exactly when both equations hold. An accepted candidate has flag zero after block $5$, so block $7$ cannot advance it again. A rejected candidate cannot advance at block $7$ either. The two bits consumed at blocks $6$ and $7$ are $1+P_1$ and $1+P_1+P_2$, and both can be one only if the candidate passed. Block $7$ restores flag one and scratch zero in every case. This gives an exact dense cyclic compiler for any succession of candidates with two quadratic constraints. It uses all eight challenge addresses and the same complete raw ordered decoder.

## Padding and the remaining clock constraint

Two blocks in modes $0,1$ with entering scratch bits $q,1-q$ preserve work and leave flag one for either colour. This replaces a forced zero on the padding by a complementary pair. It is an exact idempotent pad when the mode sequence is available.

An execution block preserving work for an odd input merges the two flags at that work value. Hence a successful validation scan that retains both possible incoming flags and never moves work cannot contain a mode-one block before the actual test has resolved their distinction. In particular, if its all-neutral run must preserve both flags on every prefix of a full challenge cube, its mode must be zero throughout that cube. An affine mode that is zero on one subcube has zero coefficients in its free coordinates. On every parallel padding subcube the mode is therefore constant. The complementary-pair padding cannot be inserted there by varying those same free coordinates. If this constant is one, a first work-preserving execution block leaves flag one. One further block with entering scratch one then necessarily advances work. This gives a direct counterexample to idempotent padding in that architecture when the next consumed colour can vary freely.

For a fixed work tap there is another invariant. Write $r=2w+v$ for the compact residual. A packet with effective colour $c$ acts by

\[
f_{\mu,c}(r)=2\lfloor r/2\rfloor+\mu+(r\bmod2)\bigl(c+\ell(\lfloor r/2\rfloor)\bigr).
\]

If the highest work coordinate in a nonzero $\ell$ is $j$, adding $K=2^j$ to $w$ toggles $\ell$. Consequently $f_{\mu,1-c}(r+2K)=f_{\mu,c}(r)+2K$. The identity passes to any word of packets with every colour complemented. In particular a word and its complemented word cannot both send two input states separated by at least $2K$ to the same reset value. If the first word sends the lower input to $z$, order forces the complemented word to send the higher input to at least $z+2K$. This excludes general padding resets that try to use an entire complementary pair of status bands as their reset domain.

## A full-cube scheduling obstruction

The issue goes beyond a prescribed split into validation and padding faces. Consider one candidate whose packet addresses are the full binary rectangle $(\gamma,r,u)$ in decreasing order, where $r$ has $d\ge4$ bits and the packet subslot $u$ has $a$ bits. Compare the valid colour $Q(r)=0$ with every invalid colour $Q(r)=\sum_{i=1}^{d-1}p_i(r_i+r_0)$ for nonzero $p$. At a fixed work $w$, allow the mode to be any affine function of all raw clock bits. Allow the consumed scratch bit to be the previous address's $Q(r)$ plus an arbitrary common correction depending on the address and $w$. The correction and clock coefficients are shared across the colour choices. Fix a common initial boundary state and scratch. Suppose the valid colour advances at least once and all invalid colours leave work unchanged. No such schedule exists in the exact packet model.

Until the first valid advance, all work values are the same. Hence the mode is one common affine function of the raw clock, even if it normally reads work. Two consecutive mode-one packets cannot have the first address at an interior challenge $r\notin\{0,\mathbf1\}$. Otherwise on every invalid run the first packet must leave flag one. At an interior challenge the two possible colour values are both attained by nonzero $p$, since the reference vector is nonzero and the row space has dimension at least two. Choose one giving scratch one to the second packet. It then advances an invalid run.

If the mode is constant zero there is no valid advance. If it is constant one, an interior consecutive pair violates the preceding condition. Otherwise let $j$ be its lowest influential raw bit, numbered from zero. The mode is constant on aligned blocks of length $2^j$ and the two blocks in each aligned pair have opposite modes. Its zero runs have length at most $2^{j+1}$. If $j\ge a+2$, a mode-one aligned block contains at least four whole challenge groups. A middle interior group gives a consecutive pair of the forbidden kind. If $j=a+1$, each fixed $\gamma$ has equally many mode-one and mode-zero aligned pairs of challenge groups. At least two mode-one pairs exist, so one has a first challenge different from zero. That first challenge is even and hence differs from all ones. Again this gives a forbidden pair. If $j=a$ and $a>0$, a mode-one interior challenge group contains at least two packets and is itself forbidden. Therefore $j\le a$ in general and $j<a$ when $a>0$.

Let $t$ be the first valid advance. The flag was reset to one, for every colour, by the last preceding mode-one packet if there is one, since none of those trajectories advanced there. With no preceding mode-one packet the flag starts from its common initial value. The intervening mode-zero packets only AND their scratch values into the flag. Thus only the scratch samples since that reset, including the one at $t$, can distinguish the valid colour from an invalid colour. There are at most $2^{j+1}+1$ consecutive samples of the previous raw addresses. For $a>0$ there are at most $2^a+1$ samples, which meet at most two challenge groups. A common initial scratch adds no constraint.

If $a=0$, then $j=0$. In each fixed $\gamma$, write $\mu(r)=r_0+\beta(\lfloor r/2\rfloor)$. An increase of $\beta$ between consecutive paired groups would create two consecutive mode-one packets starting at an interior challenge. Thus $\beta$ is nonincreasing through the stage. An affine Boolean function of the paired index in numerical order that is nonincreasing is constant or the complement of its top bit. In fact a nonzero coefficient at a lower bit would force a strict decrease in more than one disjoint pair of inputs. The sole possible two-zero run internal to a stage is therefore at $r=2^{d-1}-1,2^{d-1}$, where the last two of the three sampled reference vectors coincide. A two-zero run crossing a stage boundary has at most one nonzero sampled vector, since the samples include the last and the first neutral challenges. A shorter run has at most two samples.

In all cases the reference vectors in the final interval span at most two dimensions. A nonzero linear form in $d-1\ge3$ dimensions can vanish on all of them. That invalid colour then gives the same scratch values as the valid one throughout the interval and advances at $t$, a contradiction. The eight-challenge schedule realizes the two-dimensional case under exactly the same clock and feedback restrictions.

The repeated cycle supplies execution and rearming for a scalar candidate guard. The full-cube obstruction concerns the literal work update and a scratch fed additively from the challenge colour, even with a fixed-work correction. A construction for arbitrary cubic challenge scans needs a new mechanism for the work normalization, the colour feedback, or the mode selector.

Lean verifies the repeated cycles, the eight-challenge execution and reset, the complementary padding pair, the execution merge and extra move, the complementary-tap invariant and reset obstruction, and existence of a nonzero linear form annihilating fewer probes than the dimension. The compact formula is supplied by the [packet Lean proof](./CubicStatefulLatch.lean). The joint degree, raw fibre argument and full-cube clock obstruction are proved above. A replay checks complete candidate cycles through the raw work updates. [Lean](./CubicCompactCycles.lean) · [Axiom audit](./cubic-compact-cycles-audit.log) · [Replay](./check-compact-cycles.py) · [Replay output](./cubic-compact-cycles-replay.log)
