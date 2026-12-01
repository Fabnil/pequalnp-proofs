# An exact drop criterion for the calibrated one-third error profile

Let \(P\) be a subset of the Boolean cube, with \(0\in P\), and let
\(f:P\to\{0,1\}\) satisfy \(f(0)=1\). Fix \(t>0\) and put
\(K=2^t-1\) and \(M=3K\). An ordered list of \(q\) drops is
\[
X_1\le Y_1\le X_2\le Y_2\le\cdots\le X_q\le Y_q,\qquad
X_i,Y_i\in P,\quad f(X_i)=1,\quad f(Y_i)=0.
\]
There is an equally weighted triple of gate lists using at most \(t\)
NOT gates per list, with at most one wrong output on each word in \(P\)
and all three outputs correct at zero, **if and only if** every such
list has \(q<M\). This is a criterion at unrestricted gate size.
[Lean theorem](PromisedThirdCompiler.lean)

For necessity, the rank of a circuit's NOT transcript is monotone,
lies between 0 and \(K\), and strictly increases on each drop of
the circuit's output. In a nonempty list of target drops we can
replace \(X_1\) by 0. The first drop then occurs on mass at least
\(2/3\), and every later drop occurs on mass at least \(1/3\).
The mean rank can increase by at most \(K\), so
\((q+1)/3\le K\). Lean proves necessity for every finite distribution
with nonnegative weights summing to 1. [Finite lower bound](PromisedThirdLower.lean)

## Gate budget with arity slack

Suppose the arity is \(n\le 2M-1+d\). A path certificate at a word
\(X\) consists of strictly increasing words \(Y_0,\dots,Y_l\) in
\(P\) with \(Y_l\le X\). It starts with score \(f(Y_0)\) or a
nonnegative score \(v\le |Y_0|-d\) of that same parity. It adds one
whenever consecutive labels differ. The first kind of start forces
\(\lfloor v'/2\rfloor\) ordered drops for terminal score \(v'\).
The second kind gives \(v'+d\le |Y_l|\). Thus all certificates
have score at most \(2M-1\) under the drop condition.
[Path bounds](PromisedScorePath.lean)

Take \(S(X)\) to be the maximum of all certified scores below \(X\),
zero, and \(\max(|X|-d-1,0)\). This score is monotone. At \(X\in P\),
a length-zero certificate attains at least the weight floor.
A maximizing certificate can therefore be extended to \(X\)
without decreasing its score, and maximality forces it to retain
that score. This proves \(S(X)\bmod 2=f(X)\) on \(P\).
For all words,
\[
\max(|X|-d-1,0)\le S(X)\le |X|+1,\qquad S(X)\le 2M-1,
\]
and \(S(0)=1\). Each positive threshold \(k\) is zero below weight
\(k-1\) and one above weight \(k+d\). [Lean score and certificates](PromisedWindowScore.lean)

If ordinary circuits of size \(g\) are available for the predicates
\([S(X)\ge k]\), the weight-band compiler and three shifted roundings
give three lists, each with at most \(t\) NOT gates and size at most
\[
(2K+1)(n+1)^{d+1}\bigl((n+2)^3+2(g+d+3)\bigr)+6K+2.
\]
The constructive band step uses at most \(n+1\) restrictions to a
zero coordinate at each level, followed by a two-polarity copy and
monotone weight guards. Every path has at most \(n+1\) words.
For a partial function specified by two disjoint label sets with
polynomially verifiable witnesses, the single language of score
thresholds is in NP given those verifiers. For fixed \(d\), \(P=NP\)
therefore supplies a uniform polynomial-time generator from explicit
verifier lists. Under \(\mathrm{NP}\subseteq\mathrm{P/poly}\), the
same argument supplies polynomial-size lists by hardwiring the
verifier descriptions into circuits for the threshold language.
[Lean size theorem](PromisedThirdCompiler.lean) · [Band budget](HammingBandGateBudget.lean) · [Gate-list construction at width one](checkpoint-uniformity.md)

## A sharp limit of the weight window

For every \(M\ge2\) and \(d\ge0\) there is a total function on
\(2M-1+d\) bits with a feasible score bounded by \(2M-1\) for
which **every** feasible monotone parity score has threshold 2
varying over a weight interval of width at least \(d+1\).
Use the complement of a distinguished bit through weight \(d+2\),
then alternate by weight. The singleton at that bit forces score
at least 2. A word of weight \(d+2\) that omits that bit can be
extended through alternating layers to the all-one word. The
score ceiling forces its score to be at most 1. The exhibited
score attains the lower width. This bound concerns representation
as a threshold confined to a weight interval.
[Lean sharpness and attainment](SharpScoreWindow.lean)
