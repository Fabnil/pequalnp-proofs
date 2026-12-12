# Moving width-two partitions of ordered cubic words

Let a letter map the full numerical chain on \(s\) binary state bits to itself, and number the state bits \(x_1,\dots,x_s\) from most to least significant. The output rows are given by polynomials of joint degree at most three over a field, Boolean on all legal clock and state inputs. Each legal letter is nondecreasing in numerical order. At every legal clock the letter admits a consecutive block partition of width at most two, possibly different from the partitions of other letters. A block is closed at its lower end if the output prefix through that end depends only on the input prefix of the same length.

On a full binary clock cube there are at most two cuts that open at some clocks and close at others. The union of all open cuts comprises singletons and possibly one run of two. Thus all letters share a consecutive partition of width at most three. For an initial or terminal interval the maximum common width is four, and for an arbitrary binary interval it is five. All three bounds are sharp over every field.

Over a fixed odd finite field or fixed extension, this result and the [common bounded multiblock algorithm](block-triangular-odd-cubic-trajectories.md) give polynomial-time exact trajectory endpoints, rank-one testing and canonical safe-cut evaluation. The common partition can be found by squarefree coefficient comparison.

## A variable cut is detected by one affine clock coefficient

A cut after row \(i\) is open at a clock if the output prefix through \(i\) depends on input bits below \(i\). The width-two hypothesis makes simultaneous open neighboring cuts impossible. It also means no row can read more than one position below itself. Thus an open cut after \(i\) is detected by the difference
\[
  D_i(t,x_{\le i})=F_i(t,x_{\le i},1)-F_i(t,x_{\le i},0),
\]
where the final argument substitutes \(x_{i+1}\). Lower raw bits can be set to zero. The output rows strictly above \(i\) ignore \(x_{i+1}\) and all lower input bits. Consequently order gives \(D_i\in\{0,1\}\) everywhere on the cube. A clock is open at \(i\) exactly when \(D_i(t,\cdot)\) is nonzero.

The degree of \(D_i\) is at most two. If the cut varies with the clock, there is a clock where \(D_i\) vanishes identically on the state cube. Every degree-two pure state coefficient therefore vanishes, since such coefficients are independent of the clock in a joint degree-two polynomial. Uniqueness of squarefree representations on the binary cube justifies both coefficient conclusions. Hence \(D_i\) is state-affine at every clock.

Call a raw prefix through \(i\) active when its difference is one. Each active prefix gives an ordered pivot pair from the two choices of \(x_{i+1}\); the earlier row \(i\) output is zero and the later one is one. The pair agrees in its higher output prefix through \(i-1\). For distinct active prefixes in order, these higher output prefixes strictly increase. Otherwise the row-\(i\) value would go down within a common higher output prefix. There are only \(2^{i-1}\) possible higher output prefixes. In particular \(D_i\) cannot be constantly one on the state cube.

At an open clock, a nonconstant affine Boolean function in odd characteristic is a literal of a single raw bit. Two live slopes would give at least three values on a two-variable face. In characteristic two, all live slopes are one and the affine Boolean function is a parity, possibly complemented. In either case let \(x_v\) be the least significant live variable. Once the more significant values are fixed, activity fixes \(x_v\), leaving all other bits arbitrary. There are \(2^{i-1}\) active prefixes. Their numerical ordinals are obtained by deleting \(x_v\), because if two active prefixes agree above \(v\) then they agree at \(v\). The higher output prefix of their pivot pair is their ordinal, by the strict increase and saturation. [Lean saturation](MovingWidthTwo.lean)

If \(v<i\), vary \(x_i\) while fixing all the other raw bits in this active slice. Row \(i-1\) copies \(x_i\) since it is the last bit of the active ordinal. This opens the neighboring cut after \(i-1\), which is impossible. Thus \(v=i\). In particular exactly one choice of \(x_i\) is active for every fixed higher prefix. In characteristic two the choice can depend on that prefix.

Let \(L_i(t)\) be the coefficient of \(x_i\) in \(D_i\). It is affine in the clock and, for a cut that varies, its nonzero support is exactly the set of open clocks. Over the full clock cube that support has at least half the clocks. Pair along a coordinate of nonzero slope; at least one partner in every pair has nonzero value. [Lean half-support argument](MovingWidthTwo.lean)

## At one clock there is room for one such cut

Fix one letter with an open cut \(i\) of the state-affine type just proved. Its active raw prefixes have exhausted all higher output prefixes through \(i-1\). Since each active pair gives both values of row \(i\), they give exactly one raw prefix through \(i+1\) for each possible output prefix through \(i\). The inactive choice of \(x_i\) for any higher raw prefix gives two raw prefixes through \(i+1\) sharing that same output prefix through \(i\); their outputs agree because the row difference is zero. The matching active preimage is distinct from both. There are therefore three disjoint whole raw blocks through \(i+1\) in a single output prefix through \(i\). [Lean triple fibre](MovingWidthTwo.lean)

Suppose there is a second state-affine open cut after \(j>i\). The width-two assumption gives \(j\ge i+2\). From each of the three raw blocks take each of the \(K=2^{j-i-2}\) intervening choices of bits \(x_{i+2},\dots,x_{j-1}\). For each choice there is one active \(x_j\), and the choices of \(x_{j+1}\) give a pivot pair at row \(j\). All \(3K\) pairs have one common output prefix through \(i\), because all inputs in each of the three whole raw blocks give that prefix. The higher output prefixes of the pairs through row \(j-1\) must still be distinct in increasing order. There are only \(2^{j-i-1}=2K\) possibilities above row \(j\) with that output prefix through \(i\), a contradiction. [Lean capacity](CubicFoldCapacity.lean)

In particular all cuts that vary with the clock have pairwise disjoint open-clock sets. Each contains at least half of the cube, so at most two such cuts exist. A cut that opens at every clock cannot neighbor any cut that ever opens. Thus the global open edges have runs of length at most two. Cutting at every globally closed position yields blocks of width at most three. [Lean disjoint-support bound](MovingWidthTwo.lean)

For an initial or terminal interval use the degree-one clock measure of mass at most three. For an arbitrary interval the mass is at most four. Every varying cut has support mass at least one. The supports are disjoint, giving at most three or four varying cuts respectively. The always-open cuts are isolated from every other globally open cut. This proves the interval bounds. Selecting one adjacent two-bit block per clock cell attains both bounds, by the sharp interval selectors. [Clock measures and examples](moving-block-boundaries.md#a-sharp-support-bound-for-clock-intervals)

In odd characteristic, if two cuts vary, each has exactly half the clocks and the supports are complementary. For a nonzero affine polynomial with support exactly half, pair along a live clock bit as above. In every pair exactly one output is zero, so the part of the affine polynomial independent of the paired bit has at most two values. After scaling or shifting, it is a constant or a literal of one other bit. Accordingly the two cut clocks are opposite halves separated by fixing a single bit, or by testing equality or inequality of two bits. In characteristic two they are opposite values of one affine parity bit.

## A common width of three is necessary

With one binary clock bit \(t\) and three state bits \((a,b,c)\), select between
\[
 F_0(a,b,c)=(ab,\ a+b-ab,\ 0),\qquad
 F_1(a,b,c)=(a,\ bc,\ b+c-bc).
\]
For \(F_0\), the pair on \((a,b)\) in order is \(00,01,01,11\), with constant trailing bit. For \(F_1\) the leading bit is fixed and the trailing pair has the same table. Hence both letters are ordered on the entire state cube. Each has degree two; interpolating by \(1-t,t\) gives joint degree three. \(F_0\) opens just the first cut and \(F_1\) opens just the second. The first is witnessed by varying \(b\) at \(a=1\), and the second by varying \(c\) at \(b=1\). No common partition of width two exists.

The finite saturation, triple-fibre and support-counting steps are checked in Lean. The passage from the decoder to the finite statements is the written argument above. [Lean](MovingWidthTwo.lean) · [Axiom audit](moving-width-two-audit.log)

