# Inverse thresholds for an interior overwritten bit

Let \((y,a)\) denote a persistent \(s\)-bit state \(y\) and one fresh bit \(a\) inserted at raw position \(k\), counted from the least significant bit. At each transition, write \(\tau(t)\) back to position \(k\), and write the remaining bits using \(\Phi_t\), interpreted in the numerical order obtained by deleting \(k\). Assume \(\Phi_t\) is ordered on raw numerical states at every valid address and satisfies the joint degree-two promise over \(\mathbb F_2\). Assume \(\tau\) has bounded clock degree. A suffix threshold inverse can be followed in polynomial time until it becomes constant, reaches the queried layer, or forgets the lowest \(k\) persistent bits. In the last case the exact remaining query is a fresh **lowest** bit problem on the projected upper register. The reduction retains time dependence.

## Pull back a raw endpoint

Write a raw endpoint \(P\) as
\[
P=(2u+b)2^k+r \qquad (b\in\{0,1\},\ 0\le r<2^k).
\]
An ordered decoder pulls back a terminal threshold first to a raw interval of states at least its least endpoint. Restricting that interval to the current bit \(a\) gives the persistent threshold
\[
I_{k,a}(P)=
\begin{cases}
u2^k+r& a=b,\\
u2^k& a>b,\\
(u+1)2^k& a<b .
\end{cases}
\]
The raw endpoints zero and the full raw width give constant predicates. Persistent endpoints zero and the persistent width do likewise. The formula follows from comparing the upper block \(u\), the inserted bit, and finally the lower residue.

## Before valuation reaches the overwritten position

Consider a nonconstant persistent threshold \(z\), with valuation \(d=v_2(z)<k\). Write \(z/2^d=2m+1\). Project to the highest \(s-d\) output bits; the rectangular influence bound shows that this ignores the lowest \(d\) raw bits. On the remaining raw input write \((p,x)\), with \(x\) least significant. The highest projected outputs also ignore \(x\), so the scaled map is
\[
(p,x)\longmapsto\bigl(G_t(p),A_t(p)x+B_t(p)\bigr).
\]
Here \(A_t\) is affine in \(p,t\), with fixed slope in \(p\). If this slope is zero, \(A_t\) is zero at every valid address: a value identically one in \(p\) would give two active prefixes in a fibre of \(G_t\). Compute the raw endpoint by binary search on the ordered raw decoder. It is divisible by \(2^{d+1}\) since this row ignores \(x\). The persistent inverse has larger valuation or is constant by the endpoint formula.

Otherwise the active prefixes \(A_t(p)=1\) give an affine hyperplane with exactly one representative in each fibre of \(G_t\). Its ordinal order is given by solving for and inserting the least significant pivot bit. Consequently the first scaled raw input reaching \(2m+1\) is \((E_t(m),1)\) with the same fixed pivot for every \(t\). The map \(E_t(m)\) is affine in \((m,t)\). This is the ordered hyperplane inverse used for the highest overwrite. [Rectangular influence bound](ordered-rectangular-influence.md) · [Hyperplane inverse](one-fresh-high-compiler.md)

Since \(d<k\), the overwritten raw bit belongs to \(E_t(m)\). On a match at this bit, deleting it leaves the valuation at \(d\). The expected clock bit is affine in \((m,t)\), and the new payload is the affine vector \(E_t(m)\) with its overwritten coordinate removed. In particular the linear part in \(m\) is fixed and the forcing is affine in \(t\). Use the weighted mismatch test for the inverse affine recurrence to find the first nonmatching clock bit without expanding the path. If one occurs, the endpoint formula gives a multiple of \(2^k\) or a constant. If it does not occur, the inverse payload at the beginning of the suffix is computed by the same affine recurrence. The one transition whose fresh bit comes from the queried state rather than an earlier clock value is treated directly. There are at most \(k\) inactive steps before this affine run or the coarse phase, since an inactive step strictly increases the valuation. [Clock-forced affine mismatch algorithm](time-varying-fresh-high.md)

## After valuation reaches the overwritten position

A threshold divisible by \(2^k\) only depends on the highest \(s-k\) persistent output bits. Those bits ignore the lowest \(k\) raw input bits by the same rectangular influence bound. The induced dynamics is therefore closed on the upper persistent register and the one fresh bit. In their numerical order, the fresh bit is now least significant. Pulling such a threshold back cannot reintroduce dependence on the lower \(k\) persistent bits.

This identifies the exact unresolved component for arbitrary time-varying decoders. If the coarse projected upper map is fixed, the two-envelope bound for one fresh low bit evaluates its suffix in polynomial time; the fine phase above still allows arbitrary joint-degree-two time dependence. If \(k=s\), the coarse phase has no persistent bits and the entire model is tractable. If the coarse projection is time-varying, even ignoring its fresh bit already includes unrestricted ordered joint-degree-two words: place their states in the highest persistent bits, clear all lower bits and the inserted bit at every step, and use the original transition on the highest bits. This preserves trajectories and forced labels. A universal compiler for the resulting coarse model would therefore give a compiler for the unrestricted class. [Fixed rectangular low-bit compiler](rectangular-two-changes.md)

The inverse endpoint, the fine-stage reduction and the resulting algorithms are proved in text. The proof uses the previously checked local order and affine-inverse ingredients.
