# Exact guard reads in the dense cubic increment packet

Use the full ordered binary work register from the [dense two-letter packet](cubic-live-transport.md). Write

\[
m=2^k,\qquad X=2mV+mB+T,\qquad A=V\bmod 2,\qquad h=[V\ge2m].
\]

The work width is \(2k+3\) bits, with \(k\ge3\). Optional old scratch rails lie below the work register, and the same number of new rails follow the work output. Assume the upper work letters are the stated \(L\) and fused \(H\). Their slots may have different fixed address bits, but they share the same full cube of free clock parameters. The whole decoder has joint degree at most three. The low scratch rows may have arbitrary corrections and need not be fresh.

On the full upper half \(h=1\) the left work letter is constant. The right work map has these properties, all directly from its published formulas. For every \(V\), the entire \(B=1\) tail cube is one work fibre, and for \(B=0\) the two consecutive tails \(2t,2t+1\) share a work output. With \(h=0\) there is one extra type of overlap. The whole \(A=0,B=1\) plateau and the next \(A=1,B=0\) inputs with \(T=0,1\) share the same output. With \(h=1\), distinct \(V\)'s have distinct work prefixes and there is no cross-\(B\) overlap.

## The last right letter

Consider the even compact validation code \(X=2m+r\), \(r=2w\), with entering guard zero so that the work value is unchanged. Just before the last \(H\) the state has

\[
V=2+\left\lfloor 2r/m\right\rfloor,\qquad B=0,\qquad T=2r\bmod m .
\]

Indeed after the initial right step the word and carry are \(m+r,0\), with tail less than \(m/2\). The carry invariant \(m(V+B)+(1-B)T\) divides by two at each subsequent right step. After \(k-1\) steps it is \(2(m+r)\), giving the display. Thus the high work coordinates are fixed except for \(A\), and all other work information is in \(T\). Let \(U,W\) be the highest and next-highest bits of \(T\).

**Exact scalar classification.** On this live slice, the change with the clock of the highest scratch output can read work only through one of

\[
P(t)A+R(t)U,\qquad R(t)(U+W),
\]

where \(P,R\) are affine forms. Terms depending only on the clock or only on work are immaterial to this assertion. Both forms are attainable with the fixed \(L,H\), arbitrary choices of \(P,R\), and joint degree three. The bound concerns mixed reads at the final right letter. An earlier right letter can read more, but cannot deliver such a result through the highest scratch rail of a later right letter.

### Cubic phase sharing forces affine clock differences

Let \(S_L,S_H\) denote the highest scratch row in the two clock slices. Their sum has degree at most two, since fixing different values of some clock bits preserves the homogeneous degree-three part in the common free clock and state variables.

On the saturated \(L\) half, the highest scratch bit is a numerical threshold of the remaining raw bits. A threshold which reads its \(j\)-th most significant bit has degree at least \(j\). Its least significant influential bit has derivative supported at one point of the more significant prefix. In particular this scratch row, at every clock, ignores all raw bits below the first three after \(h\). The lower variables \(A,B,T\) and all old scratch are among these ignored coordinates.

The part of \(S_L\) depending on any ignored coordinate is therefore \((1+h)\) times a polynomial of degree at most two in the other raw variables and clock. Adding \(S_H+S_L\) shows that, for fixed \(h\) and fixed unignored high coordinates, \(S_H\) has the form

\[
\text{state-only}+\text{clock-only}+
\sum_i \lambda_i(t) z_i ,
\]

with \(z_i\) the ignored raw coordinates and \(\lambda_i\) affine in the clock. In particular the coefficients of clock-varying tail and \(A\) terms are independent of \(B,V,T\) and the other rails. This applies on off-code points as well as on the live slice.

### Ordered tails classify the mixed directions

On a \(B=1\) plateau, for either choice of \(A\) and fixed old scratch, the highest new scratch bit as a function of \(T\) is a numerical threshold. The XOR of two thresholds has an interval for its support. From the previous step this XOR is also affine in \(T\). A nonconstant affine bit on \(k\) bits has half the cube as its support. An affine interval of that size is a lower half, an upper half, or the middle half. For an interval crossing the midpoint, its restriction to the lower half is an affine numerical threshold, and hence can split that half only at its midpoint. These three intervals respectively have linear part \(U,U,U+W\).

The differences of the clock-dependent tail slopes form a linear subspace, because the slopes depend affinely on the full clock cube. This subspace is contained in \(\{0,U,U+W\}\), so has dimension at most one. If the nonzero direction is \(U+W\), two clocks with different slopes have thresholds at \(m/4\) and \(3m/4\), in one order or the other. They agree at \(T=0\) and both are nonconstant. Two clocks with the same slope have thresholds differing by a constant. Their difference cannot be one when either is nonconstant, since complementing a nonconstant threshold reverses its order. Therefore the value at \(B=1,T=0\) is constant through the clock cube, separately for \(A=0\) and for \(A=1\) at the same fixed upper prefix. Their difference forces the clock-varying slope of \(A\) to be zero. That slope is independent of \(B\), so it also vanishes on the live \(B=0\) slice.

### Both alternatives occur

For the first alternative, use \(S_L=0\) and let the highest output in \(H\) be

\[
(R+A)U+PA+R(P+1)+(P+R)B .
\]

On \(B=1\), the scratch functions for \(A=0,1\) are respectively \((P,U)\) when \(R=0\), and \((U,P)\) when \(R=1\). These are ordered throughout each plateau. At the start of \(A=1,B=0\) the scratch equals \(P\) or one respectively, equal to the end of the preceding merged plateau. It is constant on each even/odd \(T\) pair. There are no other collisions across work blocks to check. Its restriction to \(B=0\) has mixed terms \(RU+PA\) as desired.

For the second alternative use \(S_L=0\) and

\[
S_H=A(1+B)+UW+(1+R)(U+W).
\]

On a \(B=1\) plateau this is OR or AND of \(U,W\), and its maximum is one. At the next merged \(A=1,B=0,T=0,1\) it is one. Elsewhere it is constant on each merged \(T\) pair. All these formulas have degree at most two before selection of the phase, so multiplying by one phase bit gives joint degree at most three.

## Several scratch rails

Number scratch rows from highest to lowest. For row \(i\), consider the ordered projection onto the first \(i\) new scratch bits on a work plateau. On the saturated \(L\) half, the [rectangular influence bound](ordered-rectangular-influence.md) allows that projection to read at most the first \(i+2\) raw bits below \(h\). In particular all tail coordinates are ignored if \(k\ge i\). This gives the same affine clock differences in \(T\) on the \(H\) side at fixed upper prefix.

If a difference reads tail bit \(j\), flipping it toggles the difference on every pair. Restrict to the first \(j\) raw tail bits, pinning the other bits. Each of the \(2^{j-1}\) disjoint adjacent pairs must therefore change its \(i\)-bit output in at least one of the two maps. Each map has at most \(2^i-1\) strict increases. Hence \(j\le i+1\). This is sharp for \(k\ge i+2\). In \(H\) copy the first \(i-1\) raw tail bits to the first \(i-1\) scratch rows, then take OR or AND of the next two as above. Add \(A(1+B)\) in each of these rows. The two \(B=1\) plates are ordered, the shared boundary has all ones on both sides, and each \(B=0\) pair has constant scratch. Use zero on the \(L\) face. The last of these \(i\) rows has a mixed read at depth \(i+1\).

## Delaying the read

An early \(H\) can compute a fresh arbitrary affine clock/work pairing on the payload in the upper word \(V\) above its bit \(A\). Every \(H\) work fibre lies in one value of \(\lfloor V/2\rfloor\), so such a fresh bit is constant on fibres. At the first \(H\) of a validation block, this reads the full even payload sitting in \(V\). The obstruction is carrying the result to the next left phase.

**The highest new scratch cannot read any old scratch bit in an \(H\) letter.** Fix \(h\) and differentiate the highest scratch row in any old scratch bit. The saturated \(L\) half ignores that bit, so the same degree calculation makes the derivative in \(H\) affine. On the \(B=1\) plateau the numerical threshold of the tail and old rails reads only its highest three input bits. Thus the derivative ignores all old rails there and is zero on \(B=1\). An affine polynomial vanishing on \(B=1\) is a constant multiple of \(1+B\). The nonzero possibility is impossible, because then both raw work points in every \(B=0\) even/odd tail pair would have a nonconstant highest scratch output among their old rail values. At the boundary of those two adjacent work blocks this would decrease from one to zero with the same work output.

More generally let \(q_0=\min(q,k-2)\), where \(q\) is the number of scratch rails. The first \(q_0\) rows on the \(B=1\) plateau ignore all old rails by the rectangular influence bound. Their derivative in each old rail is affine at fixed \(h\), by the corresponding \(L\) argument. It vanishes on \(B=1\), so on \(B=0\) it is constant in the work, the other rails and the clock. The first \(q_0\) new rails are therefore affine in the old rails with a common matrix at every address and work value on the given \(h,B=0\) slice.

For a fixed work value this affine map of the rails preserves numeric order. Its nonzero input columns are consecutive from the highest old rail down. Otherwise a lower unit word with nonzero image would lie strictly between two raw words with identical images. The pivots of these columns are strictly ordered, and at a pivot the output equals that pivot's own input bit for all old scratch values. Together with the absence of old-rail dependence in the highest output, this means row \(i\le q_0\) reads only old rails \(1,\ldots,i-1\). Hence the leading \(q_0\) rails forget all old scratch after \(q_0\) consecutive right letters on the same supplied work trajectory, irrespective of clock or carry. A low rail cannot use the others as unrestricted storage to return its contents to the top.

The downward move is attainable. On \(B=0\) output \((T_0,y_1,\ldots,y_{q-1})\) where \(y_1,\ldots,y_q\) are the old rails in decreasing significance and \(T_0\) is the lowest tail bit. On \(B=1\) set all rails to zero. For fixed work, projecting the old scratch to its highest \(q-1\) bits preserves order. At an aliased even/odd work pair the leading \(T_0\) separates the two output ranges. The earlier \(B=1\) plateau ends at zero, so it also respects the next merged \(B=0\) block. All rows have degree at most three after gating with the phase and \(1+B\). A flag from the first old rail moves down by one on each \(B=0\) step, and survives for \(q-1\) steps on a suitable trajectory. The exact \(L\) uses only the highest old rail, so an extra promotion would still be needed to feed this lower flag into the next work increment.

### A lower-rail append forces a change in the top two work rows

One possible repair is to make \(L\) read the lower flag directly into its lowest work bit. Allow arbitrary changes to that row, keeping the other work rows of \(L\) and a common full clock cube with a right letter. On \(h=1\) its ordered threshold on the raw lower coordinates ignores all old scratch. Thus the part involving old rails is \((1+h)\) times a degree-two polynomial. On \(h=0\) and fixed work and clock, its dependence on old rails must be a numerical Boolean threshold of degree at most two, since the unchanged higher work rows do not read the rails. If it ever reads a lower rail this is an AND or OR of the two highest rails \(y_1,y_2\), so its state-quadratic coefficient of \(y_1y_2\) is one. That coefficient cannot depend on work or clock inside the degree-two quotient. The pure state cubic \(hy_1y_2\) is forced in the joint decoder.

Now keep just the two highest work rows of \(H\), and allow arbitrary changes below them. The argument also applies to its variant using the ordinary fused carry tail on both halves. The coefficient of \(y_1\) in the derivative of the lowest work output in \(y_2\), after fixing \(h\), is \(h+c\) for some bit \(c\) at the chosen clock. Here \(c\) accounts for any quadratic correction. This is because all old-rail cubic terms inherited from \(L\) in that row have a factor \(h\), and \(hy_1y_2\) is the only such term contributing to this coefficient. On the half with \(h+c=1\), every raw work value has an old rail setting with a nonzero derivative, and hence a strict increase inside its scratch block.

On \(h=0\) the right letter has highest two work bits \(00\) on all \(4m^2\) work inputs. On \(h=1\), the word \(V-m\) lies in \([m,3m)\), so the highest two work bits are \(01\) and \(10\) on two groups of \(2m^2\) work inputs each. In either half, there is a common-output band of at least \(2m^2\) work inputs for the unchanged top two rows. The remaining output suffix has only \(2m^2\) values, and cannot have at least \(2m^2\) strict increases. Thus preserving these two rows already rules out the lower append, even with arbitrary corrections in every other work row. [Lean capacity lemma](CubicGuardReads.lean)

The number of fixed rows is sharp for this argument. Write the raw work as \((h,g,z)\) with \(g\) its second bit and \(z\) the remaining \(2k+1\) bits. If keeping only the highest right row \(hg\), the auxiliary work map that is zero on \(h=0\) and writes \((g,z,\phi(y))\) on \(h=1\) is ordered, where \(\phi\) is OR or AND of the two highest old rails. Its only cubic state term is \(hy_1y_2\) in the low row, agreeing with the saturated left letter that appends \(\phi\). Their difference has degree at most two, so one phase bit selects these maps jointly cubically. The auxiliary realizes the lower append interface but uses different right arithmetic.

An affine work slot for that promotion cannot occur on the same full clock cube as exact \(L,H\). After pinning old rails and projecting to the work word, all pure cubic state coefficients are zero and state-quadratic signatures are affine in the address. Three slots with signatures \(J_L,J_H,0\) force the signature \(J_L+J_H\) at the XOR of their addresses. In that hypothetical ordered letter, project above the carry output \(B'\). The derivative in raw carry \(B\) is \(v+h e_{\rm low}\). The [projected shift classification](shift-slot-rigidity.md) forces one entire \(h\)-half to have constant upper output. In that half the lower-work derivative in \(T_1\), the second-lowest raw tail bit, is \(v'+B e_0\). Choose \(B\) so this vector is nonzero. Pin \(T_0=0\), and select all inputs with that \(B\) in the half. In increasing input order the highest changed output bit alternates zero and one. The selected inputs visit the same parity pairs of \(T/2\) for each of the \(2m\) values of \(V\), with \(m/2\) tails per value. Their outputs would all be distinct. This gives \(m^2\) distinct lower-work outputs in a range of size \(2m\), impossible. An address cube containing all three signatures is therefore excluded, even with arbitrary lower guard rows.

There is a further obstruction to doing the promotion using an affine correction of \(H\)'s work signature, for \(m\ge16\). Let \(G\) be its ordered work output at a proposed auxiliary slot. For each fixing of the old rails it has the homogeneous state-quadratic signature of \(H\). Its derivative in \(T_0\) is a constant vector, since that bit is absent from the signature. If it were nonzero, the most significant changed output row would equal \(T_0\) on every raw pair. The output would then change at every adjacent work input, including between pairs, and an ordered square work map with this property is identity. Its nonzero quadratic signature excludes this. So \(G\) ignores \(T_0\). Order also forces it to ignore every old rail. For any \(y<y'\), the raw input \((X,y')\) lies between \((X,y)\) and \((X+1,y)\) for \(T_0(X)=0\), and those endpoints already have the same work output.

At fixed \(h\), the highest scratch derivative in an old rail is affine by the original \(L\)-saturation argument. If this derivative is nonzero but ignores \(T_0\), both raw work points of some \(T_0\) pair have variable scratch, violating order. Otherwise its coefficient of \(T_0\) is one, and for every fixed setting of the other rails one work point per \(T_0\) pair has variable scratch. Two distinct such work pairs cannot then have the same work output, by the same order comparison. Promotion on any state of that half consequently requires \(G\) to be injective there after deleting \(T_0\).

This half-injectivity is impossible. Fix \(h,V\) and consider the two \(B\) branches as affine ordered maps of the \(k-1\) remaining tail bits. They must both be injective. For a nonzero input column in an affine ordered map, its most significant nonzero output position is its pivot. Order forces this output bit to equal its input bit on the entire slice, by comparing the two values of that input bit. The pivots are distinct and increase with significance of the inputs, by order of the unit words. The column for tail bit \(T_j\), \(1\le j\le k-1\), differs between the two \(B\) branches by the output unit at position \(j-1\), exactly as in \(H\). Its pivot in either branch is at least \(j-1\). The two pivots must therefore agree and strictly exceed \(j-1\). No such common pivot can lie below \(k-1\). A pivot at position \(j'\le k-2\) is precisely the row changed across the \(B\) branches by \(T_{j'+1}\), so it cannot equal the same single input bit in both branches.

Consequently in every fixed \((h,V,B)\) slice the projection dropping the lowest \(k-1\) output bits is injective on the \(m/2\) reduced tails. Each slice's full output span is at least \((m/2-2)(m/2)+1\), accounting for the maximum change in the dropped bits. The \(4m\) slices within one \(h\)-half are in disjoint input intervals in numerical order, so the sum of their output spans is at most \(8m^2-1\). For \(m\ge16\) their lower bounds exceed this. Thus even ordered off-code affine corrections with the same \(H\) signature cannot provide a highest-rail promotion.

## Fibre bounds and scope

Adding an equal number of raw and output low scratch bits does not give bounded fibres in this packet. Each \(H\) plateau with \(B=1\) has \(m2^q\) inputs and only \(2^q\) output suffix values when there are \(q\) scratch bits. Thus some full fibre has size at least \(m\). The same count on \(L\)'s saturating half gives a fibre of size at least half the work width. Even a spatially quadratic ordered work letter agreeing with doubling throughout the lowest work quarter must have large fibres, by the [quarter span argument](quartic-direct-guard.md#a-quadratic-left-shift-has-two-nearly-constant-quarters). This leaves the bounded-fibre cubic piecewise left transport available as a different spatially cubic primitive, which would need a schedule preserving its cubic state signature. The arguments here also leave open a non-affine new signature for promotion and clock faces that do not retain the same free challenge coordinates.

Lean checks the two-map pair budget, the disjoint-block capacity, the exact scalar alternatives on two remaining tail bits, and the scratch values at both types of plateau boundary in the constructions. The common phase decomposition, the full-range order reductions and the signature arguments are proved in text. [Lean](CubicGuardReads.lean) · [Audit](cubic-guard-reads-audit.log)
