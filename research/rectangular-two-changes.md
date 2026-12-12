# A fixed quadratic rectangular upper map allows short trajectory tracking

Consider a safe indexed graph with a binary address \(t\) and state \((y,a)\). Its letters have the form
\[
(y,a)\longmapsto\big(\Phi(y,a),\tau(t)\big)
\]
where \(\Phi\) is one fixed nondecreasing rectangular map from \(s+k\) bits to \(s\) bits of state degree at most two. Each coordinate of \(\tau\) is a Boolean polynomial of fixed clock degree. Both the horizon and the physical width may be exponential. The graph has a uniform polynomial-time suffix-safe cut, with no rank promise.

Define two ordered quadratic endomaps of the \(s\)-bit persistent chain,
\[
g_-(y)=\Phi(y,0),\qquad g_+(y)=\Phi(y,2^k-1).
\]
Rectangular order gives
\[
g_+(x)\le g_-(y)\qquad(x<y).
\]
After the first strict upper move the upper trajectory is monotone, as explained in the rectangular breakpoint argument. Consider the case of a strict increase. Write \(y_0,y_1,\ldots\) for the initial upper state and successive distinct upper values, suppressing waiting times. Each change is a letter of the form \(y_{i+1}=\Phi(y_i,a_i)\), for some scratch value \(a_i\). Therefore, whenever two further changes occur,
\[
y_{i+2}\ge g_-(y_{i+1})\ge g_+(y_i).
\]
By induction and monotonicity of \(g_+\), this gives \(y_{2j}\ge g_+^j(y_0)\) whenever \(2j\) changes occur. The upper envelope also gives \(y_i\le g_+^i(y_0)\) at every change. Since a strict first increase implies \(g_+(y_0)>y_0\), the latter iterates are nondecreasing.

An ordered quadratic self-map on \(s\) bits stabilizes within \(2s(s+1)\) iterations. Let its endpoint for \(g_+,y_0\) be \(y_*\). The upper envelope confines the entire actual trajectory to \(y_i\le y_*\), and the two-change comparison forces \(y_{4s(s+1)}\ge y_*\) if that many changes occur. Hence there can be at most \(4s(s+1)\) strict changes. In the decreasing case each pair of changes instead forces \(y_{i+2}\le g_-(y_{i+1})\le g_-(y_i)\), and comparison with the stabilized lower envelope gives the same bound.

The rectangular breakpoint bound shows that \(\Phi\) can depend on at most one scratch bit. At a given upper state \(y\), the next-change predicate is a Boolean function of that single coordinate of \(\tau\). It has fixed clock degree, so split intervals into binary-prefix cubes and use the small-support equality test to locate the first strict move. This evaluates the suffix in polynomial time using the strict-change bound. A lag of one address is handled by evaluating the initial transition from its given scratch then shifting the intervals queried for the remaining letters. The endpoint test gives the suffix-safe coherent cut. [Rectangular breakpoint argument](ordered-rectangular-influence.md) · [Ordered quadratic stabilization](quadratic-state-iteration.md)

Lean checks the two-change comparison for each direction. The induction, bound and compiler are proved in text. [Lean](RectangularTwoChanges.lean) · [Axiom audit](rectangular-two-changes-audit.log)
