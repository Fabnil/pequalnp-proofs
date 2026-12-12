# Structure of an active fresh-low-bit update

Let the state be \((y,a)\) in numerical order, with \(y\) the persistent \(n\)-bit register and \(a\) the least significant fresh bit. Its next value is \(\tau(t)\). The persistent output \(\Phi_t(y,a)\) is ordered with joint degree at most two over \(\mathbb F_2\). The rectangular influence bound shows that \(a\) can affect only the least significant persistent output. Write \(A_t(y)\) for the derivative of that bit with respect to \(a\). Its slope in \(y\) is fixed and its offset is affine in the clock. If its slope is zero, \(A_t\) must vanish by the capacity argument for active prefixes, and ignoring the fresh bit gives the unrestricted class. This note concerns its nonzero-slope regime. [Rectangular influence](ordered-rectangular-influence.md) · [Ordered active-prefix argument](one-fresh-high-compiler.md)

## A control bit and a shift or reset register

Let \(j\) be the least significant supported coordinate of the slope. Write \(y=(u,b,v)\) with \(b\) that coordinate and \(v\) consisting of \(j\) lower bits. Then \(A_t(y)=1\) precisely when \(b=B_t(u)\), where \(B_t\) is affine in \(u,t\). Call such an input active. Let \(G_t(y)\) give the highest \(n-1\) persistent bits, which ignore \(a\).

The active-prefix argument makes \(G_t\) an ordered bijection on the active hyperplane. Its numerical enumeration inserts \(b=B_t(u)\) into the ordered pairs \((u,v)\). Hence \(G_t\) on this hyperplane is exactly the code \((u,v)\). The full persistent output on an active input is therefore \((u,v,a)\): the high register stays fixed, and the low \((j+1)\)-bit register shifts left and appends \(a\).

For a fixed \(u\), an inactive block lies wholly before or after its active block. Order bounds its image by the adjacent active endpoints. If \(B_t(u)=0\), that inactive block is after the active block and its possible values of \(G_t\) are the end of the \(u\)-block or the start of the \((u+1)\)-block. If \(B_t(u)=1\), the possible values are the end of the \((u-1)\)-block or the start of the \(u\)-block. At a chain endpoint only the in-range possibilities are allowed. The least output bit is forced by comparison to the same active endpoints. Write \(M=2^{j+1}-1\), \(w=(b,v)\) as an integer and \(u'\) for the updated high register. The exact inactive update is
\[
 w'=
 \begin{cases}
 (1-B_t(u))M & u'=u,\\
 B_t(u)M & u'\ne u .
 \end{cases}
\]
Indeed the numerical end of an active full-output block has every lower bit one, and its start has every lower bit zero. An inactive output sharing the upper prefix of such an endpoint has its final bit constrained against that endpoint too.

For each fixed \(t,v\), the high quotient on inactive inputs is an affine ordered map \(H_{t,v}\) of \(u\) with \(\lvert H_{t,v}(u)-u\rvert\le1\). To see affineness, the quotient agrees with \(u\) at \(b=B_t(u)\), and its derivative \(D_t(u,v)\) in \(b\) is jointly affine in \(u,v,t\). The inactive quotient is \(u+D_t(u,v)\) over \(\mathbb F_2\). It is ordered because its selected inactive inputs are ordered by \(u\). The distance bound above is numerical.

Every fibre of a same-width affine map on a binary cube has the same size, a power of two. The distance bound gives fibre size at most three. In the singleton case the ordered map is identity. In the size-two case its fibres are the aligned adjacent pairs \(\{2q,2q+1\}\), and the output is within one of both endpoints, hence lies in that same pair. Accordingly all bits of \(u\) except its least significant bit \(c\) are invariant. Also the linear part in \(u\) is common across \(t,v\), so the identity case and the size-two case cannot alternate. In the second case only \(c\) can be overwritten, by an affine \(R_t(\bar u,v)\), where \(\bar u\) lists the invariant higher bits.

In this second case write \(B_t(u)=\beta c+C_t(\bar u)\). If \(\beta=1\), the admissible directions of moves force \(C_t=0\). Otherwise moving up at \(c=0\) and down at \(c=1\) would both be forbidden, although overwriting \(c\) must move at least one of the two. If \(\beta=0\), an upward move is allowed only for \(B_t=0\) and a downward move only for \(B_t=1\); hence \(R_t=1-B_t\). In this last regime, an inactive transition writes \(c'=1-B_t\) and \(w'=cM\), while an active transition preserves \(c\) and shifts \(w\). This gives explicit dynamics with two control bits \(c,b\), above a shift or reset tail of \(j\) bits. When there is no high register \(u\), only the identity quotient case applies.

## A tractable time-varying regime

In the overwrite case with \(\beta=1\), one has \(B_t(u)=c\). On an inactive transition, the exact reset formula above gives \(w'=(1-c')M\): for a noncrossing move this is the usual reset, and a crossing toggles \(c\) and reverses the reset. Consequently inactivity, once reached, is permanent.

Before it, the active shifts hold \(c\) constant. The first inactive step can be found by inspecting the bits of the initial \(w\) and then locating the first mismatch between the fixed \(c\) and the delayed \(\tau\) stream. A bounded-degree clock permits such a mismatch search over binary-prefix blocks in polynomial time. If the phase never becomes inactive, the terminal low register is the result of shifting and appending the last stream bits. Otherwise the first inactive letter can be evaluated directly. From then on \(v\) consists of repetitions of \(1-c\). The future update \(c'=R_t(\bar u,(1-c)^j)\) is a one-bit affine recurrence with fixed coefficient on \(c\) and affine clock forcing. If that coefficient is zero only the last forcing value matters; if it is one, use the parity of the affine forcing over the remaining interval. This parity is computed by summing over its binary-prefix blocks. The always-inactive reset formula then gives the terminal low register.

There is also a direct compiler in the identity quotient case when \(B_t(u)\) is constant in time along the invariant \(u\). Active shifts run until the first mismatch with that constant. The first inactive update writes its complement throughout the low register, which is thereafter fixed. These are sufficient conditions for uniform trajectory evaluation and cuts at arbitrary physical width. The identity quotient with varying \(B_t(u)\) and the overwrite case with \(\beta=0\) are not covered by these algorithms.
