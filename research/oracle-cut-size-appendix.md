# Quantitative oracle-circuit size in the rank-two cut construction

In the [relative parity cut construction](relativized-succinct-parity-cuts.md), let \(q=q(n)\le n\) satisfy \(q/\log n\to\infty\). There is an absolute \(c>0\) such that, for almost every choice of the independent base oracle, for all sufficiently large \(n\) every oracle circuit of size
\[
 s=\left\lfloor 2^{\,c q/\log_2(2+q/\log_2 n)}\right\rfloor
\]
has absolute correlation at most \(2^{-n/4}\) with the forced probe labels. The graph, the padded existential closure and the defect stay as before. Adding \(O(n)\) gates for probe specialization costs at most a constant factor in this size lower bound. In the parity tree with \(q=d\lfloor(\log_2n)/2\rfloor\), the scale is \(n^{\Omega(d/\log(d+2))}\).

## Controlling growing depth

A version of Håstad's restriction argument with explicit depth dependence suffices. Let \(F\) be an alternating unbounded-fan-in Boolean formula of depth \(D\) on \(U\) variables with at most \(S\) gates above the bottom layer and bottom fan-in one. An arbitrary bottom fan-in is handled by first inserting an extra layer of unary gates, which raises \(D\) by one and makes the old gates count toward \(S\). For absolute constants \(K,K',c_0>0\), put \(L=K(1+\lceil\log_2 S\rceil)\). If \(U/L^{D+1}\ge K'\log_2(2S)\), then
\[
 |\operatorname{corr}(F,\operatorname{PARITY}_U)|
 \le (D+1)2^{-c_0 U/L^{D+1}}.
\]
To see the uniformity, follow the proof of Theorem 3.1, keeping the losses explicit. At one stage with \(U'\) remaining variables and bottom fan-in \(t\le1+\lceil\log_2 S\rceil\), use a restriction leaving each variable free with probability \(p=1/(48t)\). The depth-two bottom subformulas admit a common \((1+\lceil\log_2S\rceil)\)-partial decision tree of depth at most \(\lfloor pU'/4\rfloor\), except with probability at most \(S2^{-\lfloor pU'/4\rfloor}\) by Lemma 3.8. A Chernoff bound gives at least \(pU'/2\) free variables except with probability \(2^{-\Omega(pU')}\) with an absolute constant. On each leaf at least \(pU'/4\) variables remain free. The bottom subformulas there have decision tree depth at most \(1+\lceil\log_2 S\rceil\). Write them as DNFs or CNFs whose top gates merge with the next layer, as in Håstad's induction. This reduces depth by one. Gates newly introduced by the replacement are bottom gates, so the original bound \(S\) on the number of gates above the bottom layer still applies.

There are at most \(D\) stages, at most a factor \(L\) drop in the number of free variables per stage, and the size condition makes \(S2^{-\lfloor pU'/4\rfloor}\le 2^{-\Omega(pU')}\) throughout. At depth two, Lemma 3.3 with \(p=1/(10t)\) gives a decision tree shallower than the number of free variables with exceptional probability \(2^{-\Omega(U'/t)}\). Such leaves have zero parity correlation. Conditional on any restriction and decision tree leaf, the unqueried free bits are uniform, and taking absolute values after conditioning gives the claimed total exceptional bound. A literal formula already has zero parity correlation for \(U>1\). For arbitrary bounded-depth gate patterns, inserting unary gates to alternate layers can at most double the depth and multiplies formula size by \(O(D)\). [Håstad, *On the Correlation of Parity and Small-Depth Circuits*, Lemmas 3.3 and 3.8](https://people.kth.se/~johanh/paritycorr.pdf)

## Parameters in the moment proof

Take \(r\) to be the least even integer at least \(s^2\). For fixed \(x\) and all flags outside the active slice fixed, the transcript expansion uses ordinary Boolean depth
\[
 D_0=O\!\left(1+\log_2\bigl(2+\log_2 s/\log_2 n\bigr)\right).
\]
Indeed a base live flag can be seen only through a query of length at least \(2n+q+2\), and inside a padded query the length decreases by a square root. A top-level oracle circuit of size \(s\) has at most \(s\) query gates and query lengths at most \(s\). An expansion for an encoded existential query uses at most \(2^{O(s)}\) subexpressions at any one stage per expanded gate, by enumeration of the free inputs and the guessed transcript. The formula after expansion therefore has log size \(O((D_0+1)s)\). Under XOR of at most \(r\) fixed predictions, the depth remains \(D=O(D_0+1)\) even after alternating-layer padding, and the log size is \(O(r+(D_0+1)s)=O(s^2)\). This applies also after fixing the flags off a single free row.

Now \(\log_2 L\le 2\log_2 s+O(1)\) and \(D+1=O(1+\log_2(2+q/\log_2n))\). Choosing \(c\) sufficiently small gives \(L^{D+1}\le 2^{q/2}\) for all large \(n\). The uniform restriction bound with \(U=2^q\) shows that every nonempty product moment over distinct rows, of order at most \(r\) has absolute value at most
\[
 \epsilon=(D+1)2^{-c_0 2^{q/2}}.
\]
In particular \(\log_2(1/\epsilon)\gg nr\), since \(q\gg\log n\) and \(\log_2 r\le 2cq+O(1)\). Also \(r\le2^{n/4}\) since \(q\le n\) and \(c\) is small. With \(M=2^n\) rows and threshold \(2^{-n/4}\), the even-moment bound gives probability at most
\[
 2^{nr/4}\big((r/M)^{r/2}+\epsilon\big)\le 2^{-\Omega(nr)}
\]
of failure for a specified \(s\)-size oracle circuit description. There are at most \(2^{O(s\log(n+s))}\) such descriptions when ports are counted, including all nonuniform choices. Since \(r\ge s^2\), the union bound still has summable failure probability. The same oracle therefore supplies the claimed quantitative average-case size lower bound for all sufficiently large \(n\).
