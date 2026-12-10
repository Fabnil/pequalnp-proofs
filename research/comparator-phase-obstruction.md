# Programmable forward and backward comparison requires degree five

The [streamed ordered comparator](./streamed-cubic-comparison.md#two-ordered-comparison-letters) has forward and backward letters of joint degree three in the work state and a supplied comparison bit. A decoder that extracts that bit from a read-only target field by a programmable position, while supporting the backward letter as another configuration, requires joint degree at least five. The bound holds regardless of how many pointer bits or phase bits are provided and allows arbitrary ordered behavior on unused pointer codes. A degree-five decoder exists for the local interface. The result concerns these comparison letters and a work-independent program prefix. [Exact numerical definitions](./StreamedCubicComparison.lean#L14)

## A threshold constraint on quartic parameter dependence

Write $G,H,P$ for the three highest work bits, and fix all lower work bits to zero. Let $q\in\{0,1\}$ be one target bit and let $z$ collect the remaining pointer and phase bits. Assume that for every $z,q$ the work update is nondecreasing. Its highest output coordinate, restricted to the eight states of this three-bit face, is a threshold $[a\geq k]$ on $a=4G+2H+P$, for some $0\leq k\leq8$.

Write $\gamma(z,q)$ for the coefficient of $GHP$ in that coordinate. It is the parity of the truth table on the eight-point face. Since the table is a threshold, $\gamma$ is the parity of $k$. If $\gamma=0$, the threshold is even, so the output on this face is independent of $P$. Its $GP$ coefficient is then zero.

If the full decoder has joint degree at most four, $\gamma(z,q)$ is affine in $z,q$. Suppose $\gamma$ is independent of $q$ at even one configuration $z$. Then its affine coefficient of $q$ is zero everywhere, so write $\gamma(z)$. The coefficient $\delta(z)$ of $qGP$ is also affine in $z$. By the threshold observation it vanishes wherever $\gamma=0$. If $\gamma$ takes both values, then $\delta$ is constant on $\{\gamma=1\}$. For example, if $a,b$ both give $\gamma=1$ and $\gamma(c)=0$, affineness gives $\gamma(a+b+c)=0$ and consequently

\[
0=\delta(a+b+c)=\delta(a)+\delta(b)+\delta(c)=\delta(a)+\delta(b).
\]

The same conclusion holds for the coefficient of $qHP$. This constraint uses only order on an eight-point face and the degree budget. The configurations may include state coordinates of arbitrary program registers, provided the work transition at each fixed program value is nondecreasing. This holds in particular when the output program prefix depends on the input prefix and clock, with no dependence on the work state. [Lean proof of the threshold and affine constraint](ComparatorPhaseObstruction.lean)

## Apply it to the two comparator letters

In the original work code the two high guard bits are $G$ and $J$. Write $H=J$, let $P$ be the highest payload bit, and put $L=G+H$. For supplied comparison bit $b$, the forward and backward highest rows are

\[
G_F=G+L(1+G+b)(G+P)
   =G+HP+GHP+b(G+GH+GP+HP),\qquad
G_B=G+L(G+b)=GH+b(G+H).
\]

Both formulas are exact on the full work cube. Thus the forward row has $\gamma=1$, and its $GP$ coefficient is $b$. The backward row has $\gamma=0$. Equivalently, on the eight-point face the forward thresholds are 3 and 5, and the backward thresholds are 6 and 2. [Lean verification of the comparator thresholds](ComparatorPhaseObstruction.lean)

Suppose the decoder reads a target word $t$ at two different positions using two fixed forward configurations $z_i,z_j$, neither depending on $t$. Its forward top row at these configurations must be $G_F$ for $b=t_i$ and $b=t_j$, respectively. Suppose also that at even one configuration it realizes the backward top row. Fix all target bits except $q=t_i$ to zero. At $z_i$ the coefficient of $qGP$ is one. At $z_j$ that coefficient is zero. Both have $\gamma=1$ for both values of $q$. The backward configuration supplies $\gamma=0$. This contradicts the affine threshold constraint.

The argument permits different forward and backward pointer encodings and different phases at every position. It does not assume that the decoder explicitly computes a comparison bit. Its quantifiers only require the tested forward configurations to remain fixed while the raw target bit varies. Having a register whose legal contents already depend on the target would change this assumption.

Conversely, a one-hot pointer $a$ and the polynomial $b=\sum_i a_i t_i$ give a local decoder of degree five. Keep the pointer unchanged and use an independent control bit to select the forward or backward comparator at supplied $b$. The comparator rows are cubic in their state and supplied bits and are affine in $b$. Substituting $b$ therefore raises their degree to at most four, and choosing the direction adds at most one. For arbitrary raw pointer contents, the sum still gives a Boolean bit, so both choices are ordered on the entire work chain. This gives the exact degree threshold for the specified local interface. It does not build the pointer advance or the guarded transfer.

## The highest row is already forced by a few padded states

The obstruction persists if correctness is only imposed on the usual local padded code, rather than on the whole raw comparator. Let the payload width be at least four, set $h=2^{K-1}$ for payload width $K$, and fix the last payload bit to $d\in\{0,1\}$. This gives a work register of $K+2$ bits. Suppose the forward letter is prescribed on states with this padding, and the backward letter must undo it on their forward images. Work letters may use arbitrary ordered off-code completions.

The forward threshold for $b=0$ is at raw position $3h$, and for $b=1$ at $5h$. In either case, two padded input states at distance two straddle it. Monotonicity leaves at most one possible point of disagreement in an alternative highest row. For the inverse, take the consecutive padded inputs

\[
x_-=4h-2+d,\qquad x_+=4h+d
\]

on opposite sides of the input head boundary. Their forward images are

\[
\begin{array}{c|cc|c}
b & F_b(x_-) & F_b(x_+) & \text{gap}\\ \hline
0 & 6h-4+3d & 6h & 4-3d\\
1 & 2h-1 & 2h+3d & 1+3d.
\end{array}
\]

The inverse highest row is zero and one at those two respective images. Hence any alternative ordered inverse can differ from its standard highest row at at most three points. The agreement requirements can be reduced to the two forward threshold sentinels and two inverse sentinels for each $b$.

On a full Boolean cube of $K+2$ state bits a nonzero polynomial of degree at most four has support at least $2^{K-2}$. To see this, choose a maximum-degree monomial and fix all variables outside it arbitrarily. Each remaining cube has nonzero top coefficient and contributes at least one support point. For $K\geq4$ this support bound exceeds three. A hypothetical quartic decoder therefore has the exact forward and backward highest rows even with these weaker prescriptions. The obstruction applies unchanged. [Lean checks of the inverse gaps and the window for disagreement](ComparatorPhaseObstruction.lean)

A degree-four compiler that keeps order and uses a flat work-independent program prefix must therefore change the comparison primitives or arrange that the forward program configurations themselves depend on the target. Adding address bits, allowing more pointer lanes, or placing the fixed forward and backward stages in different clock sectors does not meet the stated interface at degree four. [Axiom audit](comparator-phase-obstruction-audit.log)
