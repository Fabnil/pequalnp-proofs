# An even-code bridge for the cubic carry and borrow bands

The [borrow companion](cubic-borrow-companion.md) exits at work \(3m+w-\delta\), with \(\delta\in\{0,1\}\) its borrow decision. There is a two-letter ordered bridge from this code to \(2m+w-2\delta\) whenever \(w\) is even and \(w\ge\delta\). The bridge has a common cubic decoder with the positive and negative sweeps. It consumes no retained work comparison or tail-parity sample at its boundary.

## A full affine family of right letters

Use \(X=2mV+mB+T\) and \(A=V\bmod2\). Keep the upper \(V'\) of the existing right sweep. For two independent mode bits \(\sigma,\rho\), let the new carry be AND if \(\sigma=0\) and OR if \(\sigma=1\). Let the highest new tail bit be \(A+B+\sigma\). Write \(\tau=\sigma+\rho\). Below that highest tail bit use \(\lfloor T/2\rfloor\) when \(B=\tau\), and otherwise use a constant all-\(\tau\) suffix. Denote the \((\sigma,\rho)=(0,1)\) letter by \(H_*\) and the \((1,1)\) letter by \(H_\dagger\). The modes \(00,10\) are the original addition and subtraction.

The four local range lists in input \(AB\) order are given below. Each entry gives carry and tail range.

| Mode | \(00\) | \(01\) | \(10\) | \(11\) |
|---|---|---|---|---|
| \(00\) | \(0,[0,m/2)\) | \(0,\{m/2\}\) | \(0,[m/2,m)\) | \(1,\{0\}\) |
| \(10\) | \(0,\{m-1\}\) | \(1,[0,m/2)\) | \(1,\{m/2-1\}\) | \(1,[m/2,m)\) |
| \(01\) | \(0,\{m/2-1\}\) | \(0,[m/2,m)\) | \(0,\{m-1\}\) | \(1,[0,m/2)\) |
| \(11\) | \(0,[m/2,m)\) | \(1,\{0\}\) | \(1,[0,m/2)\) | \(1,\{m/2\}\) |

The only cross-block overlap is between \(01\) and \(10\). On each active \(B=\tau\) block, two adjacent even and odd tails can have the same work output. In the scratch suffix write \(T\bmod2\) followed by an old leading fixed-length prefix on an active block. On the inactive block fill that suffix with \(\tau\). For \(\tau=0\) the earlier member of the cross-block overlap has the minimum suffix. For \(\tau=1\) its later member has the maximum suffix. A common highest comparison \(W(V\mathbin{\gg}1,t)\) is constant on any merged work fibre. A common final pure clock rail may also be appended. This gives full numeric order, including arbitrary old scratch bits. The low-half upper word merges only adjacent \(V\)'s with the same \(V\mathbin{\gg}1\), and the high-half upper word separates different \(V\)'s.

Every mode correction on the work rows is affine in the state. The carry is \(AB+\sigma(A+B)\). Its highest tail bit changes by \(\sigma\). For each lower tail row or scratch discriminator row, with supplied old bit \(v\), the signed gate is

\[
(1+B+\tau)v+(B+\tau)\tau .
\]

Relative to \(\tau=0\) this changes by \(\tau(v+B+1)\). The right rows are therefore jointly quadratic before selection by the existing left/right phase bit, provided the mode bits are affine address readouts and \(W\) is jointly quadratic. The same holds if \(\rho\) reads an affine function of \(V\mathbin{\gg}1\), since it is constant within each low-half pair of \(V\)'s. A common pure cubic final rail needs no phase multiplication. All four clock modes preserve raw order, so no assumption that a fourth combination is unused is needed.

## Exact bridge

On \(X=3m+w-\delta\) the input has \(V=1,A=B=1\). The \(H_*\) output has \(V'=0,B'=1,T'=\lfloor(w-\delta)/2\rfloor\). Set the top scratch comparison to zero at this slot on \(V=1\); for the target comparator \(1+\mu+\sum_{i\ge1}\lambda_iV_i\), this is \(\mu=1\). The output work is below the left saturation threshold. The next \(L\) gives

\[
2\bigl(m+\lfloor(w-\delta)/2\rfloor\bigr)=2m+w-2\delta
\]

for even \(w\). In particular neither the lower retained comparison nor its own parity needs to be copied to the top rail.

The pair \(H_\dagger,L\) is a neutral companion on positive even codes. At \(X=2m+w\), \(V=1,A=1,B=0\), and \(H_\dagger\) writes the same form \(m+\lfloor w/2\rfloor\). With a zero highest scratch it returns exactly \(2m+w\) under \(L\). Thus once a positive even boundary has been reached, arbitrary extra alternating neutral pairs can be inserted.

## Clock placement for the original compact code

The work arithmetic permits either sign, both bridge modes, and two-letter bridge padding. This fact does not by itself place the pair densely after each long sweep. If the original \(L\) and the right family are selected by a single affine raw-clock bit, a long repeated phase implies all interior phase runs have length at least the weight of its least significant supported bit. In particular that same phase cannot supply an interior sequence of alternating singleton runs. The neutral pair solves padding once the alternating section has been introduced.

The [alternating-code construction](dense-cubic-bidirectional-arithmetic.md) avoids this issue by changing the late emitted tail bits and reserving the last right and first next left slots for normalization. It supplies a dense fixed binary layout for both signs.

One proposed alternative is to fuse an extra division into the first high right step, using \(\lfloor V/2\rfloor-M/2\). It would reserve the final right slot for \(H_*\). With the ordinary low right projection preserved, the highest low input still attains \(M-1\) and the first high input goes to \(M/2\). This violates numeric order. Lowering that low-half endpoint or changing the transport phase geometry is an additional step.

Lean checks the local four-way order, the two bridge frames and the even-code rounding equality. Full-chain order and the degree and clock arguments are textual. [Lean](CubicBandBridge.lean) · [Axiom audit](cubic-band-bridge-audit.log)
