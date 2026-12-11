# The sharp stabilization bound for a single ordered letter

Let \(f\) be a nondecreasing self-map of the \(s\)-bit numerical chain.
Number the bits from most to least significant. A letter has lookahead
\(k\) when output row \(i\) reads only raw bits through \(i+k\).
There is no degree bound here.

With lookahead one, the largest possible number of applications before
stabilization is exactly \(s(s+1)/2\). With lookahead two, there are
single extensive letters on \(2m\) bits whose trajectories need at least
\(2^{m+1}-2\) applications to reach a fixed point. Both families have
polynomial-time point evaluators.

This strengthens the [quadratic single-letter iteration bound](quadratic-state-iteration.md)
using its dyadic departure argument directly on dependency displacement.
It also isolates the role of time variation in the
[one-bit PSPACE-complete family](one-bit-lookahead-hardness.md).

## Upper bound for lookahead one

The order of the first comparison in an orbit is preserved by all later
steps. For an aligned interval of \(2^r\) raw states, leaving above or below
its boundary is determined by the first \(s-r\) output bits. With
lookahead one, the exit test is constant within each half of that raw
interval. In a nondecreasing orbit which eventually exits above it, the
upper half maps out in one step, by monotonicity. The part in the lower
half exits that smaller interval and satisfies the same argument. Hence a
departing orbit visits an aligned block of size \(2^r\) at most \(r+1\)
times. The downward case uses the lower half at each split.

Use induction on the full bit width. If the starting and terminal states
are in the same top half, restrict and clamp the letter to that half.
Clamping preserves the dependency bound, since each output prefix of the
clamped map is the clamped value of the original output prefix. The
actual orbit does not change. If the orbit crosses from one half to the
other, it spends at most \(s\) visits in the departing half and the rest
fits the inductive bound in the final half. With zero bits the orbit is
already fixed. This gives \(s+(s-1)+\cdots+1\).

## Tight lookahead-one example

Write \(v=2^s-1\). For every integer \(1\le y\le v\) put
\[
 a_y=y-2^{\max(\nu_2(y)-1,0)},\qquad
 f(x)=\max(\{0\}\cup\{y:a_y\le x\}),
\]
where \(\nu_2\) is the exponent of two in a positive integer. The map is
nondecreasing, and \(f(x)>x\) for \(x<v\) since \(a_{x+1}\le x\).
The threshold for \(f(x)\ge y\) is \(\min_{z\ge y}a_z\). For
\(r=\nu_2(y)\ge1\), it is a multiple of \(2^{r-1}\). The candidate
\(a_y\) has that alignment. If \(z>y\) and \(\nu_2(z)\le r\), then
\(z-y\ge2^{\nu_2(z)}\), so \(a_z\ge y>a_y\). All other candidates
have the required alignment too. In particular the thresholds at
multiples of \(2^r\) use only the first \(s-r+1\) input bits. This is the
lookahead-one property.

An equivalent evaluation rule finds the first pair \(01\) from the high
end, changes that zero to one, and clears every lower bit. If there is no
such pair, set the final bit to one. In fact crossing a threshold
\(y>x\) with \(\nu_2(y)=r\ge1\) in the definition requires \(x\) to
be in the upper half of the aligned block of \(2^r\) inputs just below
\(y\), which is exactly the pair \(01\) at those two positions of \(x\).
The largest eligible threshold corresponds to the first such pair.
When there is none, the raw word consists of ones followed by zeros and
one can move only by setting the final bit.

The orbit from zero visits the aligned blocks with prefixes
\(0,10,110,\ldots,1^{s-1}0\) in that order. In a block with \(r\)
free bits it enters with a zero suffix. The rule first sets the lowest
suffix bit, then moves that one left by one position at a time. When
it reaches the upper edge of the suffix its next move changes the block's
leading zero and clears all lower bits, entering the next block. For
\(r=0\) the one visit is followed by the exit. These are \(r+1\) visits
for each \(r=s-1,\ldots,0\), before reaching the all-one fixed state.

## Exponential stabilization time at lookahead two

Use \(m\) radix-four digits encoded by adjacent pairs of raw bits.
For one digit, define \(B_1(a)=\min(a+1,3)\). For \(m>1\), write a
state as its highest digit \(a\) followed by suffix \(u\). Set
\[
B_m(a,u)=
\begin{cases}
 (a,B_{m-1}(u)),&u<2^{2m-3},\\
 (a+1,0),&u\ge 2^{2m-3}\text{ and }a<3,\\
 (3,2^{2m-2}-1),&u\ge 2^{2m-3}\text{ and }a=3 .
\end{cases}
\]
The second and third branches read the leading bit of the next pair.
Thus the first row of each raw pair can read through at most two more
positions, and no suffix row needs any farther-right bit. In each
fixed leading-digit block the low branch is nondecreasing by induction.
Its image precedes the no-smaller constant image of the high branch.
The maximum of block \(a<3\) is \((a+1,0)\), at most the minimum of
the next block. Hence the full map is nondecreasing, and it is
extensive by induction on \(m\).

Let \(q_m\) be the first time the trajectory from zero has top digit two.
It takes \(q_{m-1}\) steps for the suffix to trigger one advance of
the upper digit, followed by one step to advance and reinitialize the
suffix. Both the advance from zero to one and the advance from one to
two have this form. Thus \(q_1=2\) and
\(q_m=2(q_{m-1}+1)=2^{m+1}-2\). Reaching a fixed point cannot precede
the step when the top digit first becomes two. These are iteration counts
for maps with explicit point evaluators. Their polynomial degrees can grow
with the number of state bits.

