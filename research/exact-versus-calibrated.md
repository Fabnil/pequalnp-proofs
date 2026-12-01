# Exact versus calibrated computation at the critical arity

There is an explicit family in P with three polynomial-size calibrated samples using at most $t$ NOTs each, for which every exact circuit with at most $t+1$ NOTs requires $\exp(\Omega(N^{1/4}))$ gates. An exact $t+1$-NOT circuit exists at unrestricted size. At the same arity $N$, these NOT budgets are $\operatorname{Fisch}(N)-3$ and $\operatorname{Fisch}(N)-2$. Circuit gates are fan-in-two AND and OR, unary NOT, and constants. The construction imposes no depth cap.

## Target and drop count

Let $t\ge2$, $K=2^t-1$, $N=6K-1$, $r=t+1$, and $M=2^r=2K+2$. Since $2^{t+2}< N+1<2^{t+3}$, $\operatorname{Fisch}(N)=t+3$. Partition the inputs into $n=2K-2$ data bits $x$ and $\ell=2M-3=4K+1$ clock bits $y$. Let $h:\{0,1\}^n\to\{0,1\}$ be nonconstant monotone, so $h(\mathbf0)=0$ and $h(\mathbf1)=1$. Define

$$
 f(x,y)=1\oplus h(x)\oplus (\lvert y\rvert\bmod2).
$$

On every saturated increasing chain of the full cube, a clock step flips $f$, and exactly one data step flips $f$ because $h$ grows from 0 to 1. This gives $\ell+1=2M-2$ flips, starting with $f=1$, and exactly $M-1$ drops. Refining any increasing chain to a saturated one cannot lose a drop. Thus $D_f=M-1$. The score $\lvert y\rvert+1+h(x)$ is monotone, has parity $f$, and is bounded by $2M-1$. Its thresholds are monotone and each has a finite monotone DNF. The score compiler therefore gives an exact circuit using $r$ NOTs at unrestricted size. [Score compiler](./CompressedHeightCompiler.lean)

## Lower bound for exact circuits

In an exact circuit with at most $r$ NOTs, let $\rho(x,y)\in[0,M-1]$ be its transcript rank, reading the inputs to its NOTs in topological order, earliest most significant. For comparable words, the first differing transcript coordinate can only rise because all prior NOT outputs match and can be frozen. With all NOT outputs matching, the circuit output cannot drop. Consequently $\rho$ is monotone and increases strictly across every drop of $f$.

If $h(x)=0$, the chain from $(x,\mathbf0)$ to $(x,\mathbf1)$ that flips the clock bits one by one has $M-1$ drops. Hence $\rho(x,\mathbf0)=0$. If $h(x)=1$, $f$ drops from 1 at the full bottom to 0 at $(x,\mathbf0)$, so $\rho(x,\mathbf0)>0$. We have extracted the exact function

$$
 h(x)=1[\rho(x,\mathbf0)>0].
$$

To compute the right side by a monotone circuit, pin $y=\mathbf0$, replace every NOT output by 1, and take the OR of their input taps in this shared modified circuit. If the actual transcript is all zero, all actual NOT outputs coincide with the pins and the OR is zero. Otherwise, at the first nonzero actual tap all its upstream NOT outputs coincide with the pins, so the frozen value of that tap is still one. All operations of this test are monotone. An exact circuit of size $s$ therefore gives a monotone circuit for $h$ of size at most $s+r+O(1)$.

Take $h$ to be exact bipartite perfect matching on two shores of $m=2\lfloor\sqrt n/2\rfloor$ vertices, ignoring $n-m^2$ data bits. It has uniform ordinary polynomial-size circuits by the standard graph matching algorithm. Rao's Corollary 2, in the September 3 version, proves $\exp(\Omega(\sqrt v))$ gates for the monotone gap problem on $v$-vertex bipartite graphs with either a perfect matching or no matching of size $v/4$. Exact perfect matching also solves this promise, and fixing the ignored bits costs no gates. With $v=2m=\Theta(\sqrt N)$, the exact bounded-NOT lower bound is $\exp(\Omega(N^{1/4}))$. [Rao, Theorem 1 and Corollary 2](https://homes.cs.washington.edu/~anuprao/pubs/matchinglowerbound.pdf) · [ECCC paper](https://eccc.weizmann.ac.il/report/2026/129/)

## Polynomial-size calibrated triples for the same target

Use the alternative score

$$
 S(x,y)=\lvert y\rvert+2\left\lfloor \frac{\max(\lvert x\rvert-1,0)}2\right\rfloor+1+h(x).
$$

It is monotone and has parity $f$. At the full bottom $S=1$. At the full top $\lvert x\rvert=n$ is even and $h=1$, so $S=N$. To see the locality, put $w=\lvert x\rvert+\lvert y\rvert$. For $\lvert x\rvert=0$, $S-w=1$. For positive odd $\lvert x\rvert$, $S-w=h(x)$. For positive even $\lvert x\rvert$, $S-w=h(x)-1$. Thus $w-1\le S\le w+1$ everywhere. The threshold $[j\le S]$ is constant zero below weight $j-1$ and constant one above weight $j$, hence it is the canonical extension from a width-one Hamming band.

If $h$ has an ordinary circuit of size $g$, every score threshold has an ordinary circuit of size $O(N^2+g)$. For example, tabulate all weight thresholds on the two input blocks by the standard prefix recurrence. A threshold of $\lvert y\rvert+2\lfloor\max(\lvert x\rvert-1,0)/2\rfloor+1$ is a disjunction over lower bounds on the data weight, with the corresponding threshold on the clock weight. Evaluate this test at the two thresholds distinguished by $h=0$ and $h=1$. The width-one compiler turns the resulting ordinary threshold into a monotone circuit of size $a=O(N^4+Ng)$. The three-shift score rounding then gives three samples with at most $t$ NOTs and $(2K+1)a+6K+2=O(N^5+N^2g)$ gates each. They all agree at score 1, including the bottom, and exactly one errs at every other score. The same monotone thresholds also give an ordinary polynomial-size *exact* circuit with $t+2=\operatorname{Fisch}(N)-1$ NOTs, since $S<2\cdot 2^{t+2}$. [Width-one monotone compilation](./NearFischerCompiler.lean) · [Three-shift rounding](./TripleRankRound.lean)

## Consequence for transferring restricted-negation lower bounds

The family already has $D_f=2^{t+1}-1$, the exact inversion budget at $\operatorname{Fisch}(N)-2$. Thus a generic polynomial-size passage from calibrated $t$-NOT triples to exact $(t+1)$-NOT circuits fails even when the latter circuits exist at unrestricted size. The generic critical-cut passage uses $t+2$ NOTs. On this family the clock stays saturated for the exact $t+1$-NOT rank while the joint rank of a calibrated triple has $K-2$ units of drop capacity to spare. The weight correction in $S$ exploits that additional range and localizes all its thresholds. [Critical-cut compiler](./CriticalScoreCompiler.lean)

Kardeş's ECCC abstract states an unrestricted-depth exact lower bound at Fischer's budget minus two and a complexity-class barrier at Fischer's budget minus one. The construction above directly compares exact and calibrated computation on the same P family and the same arities. The earlier fixed-depth CNF separation concerns the calibrated task itself. The earlier separate-clock calibrated lower uses additional raw arity to saturate the *joint* budget. [Kardeş, TR26-354](https://eccc.weizmann.ac.il/report/2026/354/) · [Fixed-depth CNF case](even-rail-depth-separation.md) · [Separate-clock calibrated lower](./separate-clock-lower.md)


## Lean verification

The finite theorem checks the same target at the same critical arity. It gives the calibrated upper bound at budget $t$, feasibility and the monotone extraction at budget $t+1$, and an explicit polynomial upper bound at budget $t+2$. The calibrated cut reads only the data bits. It accepts precisely at zero data weight or at odd data weight with $h(x)=1$. The asymptotic application invokes Rao's matching lower bound. [Combined theorem](./ExactClockSeparation.lean) · [Lower reduction](./ExactClockLower.lean) · [Calibrated construction](./ExactClockUpper.lean)
