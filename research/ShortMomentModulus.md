# Short moduli and hashed votes for exact moment synthesis

Let \(A\subseteq\{0,1\}^n\) have \(N\ge1\) elements. Let \(D\ge1\)
integer features \(g_j\) satisfy \(|g_j(x)|<2^{b_j}\), with \(b_j\ge1\).
Assume that a single \(n\)-input circuit of size \(S\) gives all their
signed binary representations. The circuit model allows all binary
Boolean gates, unrestricted fan-out and free input wires and constants.

For any Boolean labelling of \(A\), let \(f\) be the lexicographically
first labelling of \(A\) with the same integer feature sums, ordering
points by their binary addresses and labels with zero first. Put
\[
 B=1+D+\sum_j b_j,\qquad
 a=\min\{n+1,\lceil\log_2(2^{20}B^2)\rceil\},\qquad
 m_j=b_j+a,\quad W=1+\sum_j m_j.
\]
Write \(m_*=\max_j m_j\). Then a circuit agrees with \(f\) on \(A\)
with at most
\[
 S+O\left((1+\log N)W^2
          [\,n(1+\log W)+m_*\textstyle\sum_j b_j+W\,]\right)
\tag{1}
\]
gates. The constants are absolute. This is an existence result. The
circuit does not need to recognize \(A\). Its outputs outside \(A\)
are unrestricted. The empty domain and empty feature family admit a
constant solution.

For jointly evaluable Boolean features, (1) gives
\[
 S+O\left((1+\log N)(D+1)^2(D+n+1)(1+\log(D+1))^3\right).
\tag{2}
\]
The previous cubic bound for arbitrary domains was
\(S+O((D+1)^3(n+1)^5)\).
[Previous result](CubicExactMomentSynthesis.md)

## Integer minimality and small modular cancellation mass

Set \(s_x=2f(x)-1\). For every positive pivot \(i\) and subset \(U\)
of addresses above \(i\), there is a \(j\) such that
\[
 g_j(i)+\sum_{x\in U}s_x g_j(x)\ne0.
\tag{3}
\]
Otherwise flipping the pivot and the bits indexed by \(U\) preserves
the integer sums and lowers the word. This is a claim about integer
sums, even when the proof uses much smaller moduli.

Let \(q_j=2^{m_j}\), \(G=\prod_j\mathbb Z/q_j\mathbb Z\),
\(v_x=(g_j(x)\bmod q_j)_j\), and \(T=100W\). Consider independent
inclusion of later points in a random \(U\) with probabilities \(p_x\)
and \(\sum_x p_x\le T\). If (3) cancels in \(G\), one of its
nonzero integer coordinates has magnitude at least \(q_j\).
Since each summand in this coordinate has magnitude at most \(2^{b_j}\),
this requires \(|U|+1\ge2^a\).

If \(a=n+1\), there is no such \(U\), as \(|U|+1\le N\).
Otherwise \(W\le23B^2\), from \(a\le21+2B\) and
\(W\le 1+B(1+a)\). In this case \(2^a\ge2^{20}B^2\ge16(T+1)\).
Thus \(|U|\ge8T\). Taking expectations of \(2^{|U|}\) gives
\[
 \Pr[|U|\ge8T]\le2^{-8T}\prod_x(1+p_x)
 \le 2^{-8T}e^T\le e^{-3T}.
\tag{4}
\]
This controls the probability of cancellation modulo \(G\) even when
some large subsets cancel.

For a character \(\chi_\theta\) of \(G\) write
\[
 F_i(\theta)=\prod_{x>i}(1-p_x+p_x\chi_\theta(s_xv_x)),
 \qquad M_i=\sum_\theta |F_i(\theta)|.
\]
Expanding the product and using character orthogonality shows that
\(\sum_\theta\chi_\theta(v_i)F_i(\theta)\) equals \(|G|\) times
the cancellation probability. It lies in \([0,|G|e^{-3T}]\),
which is contained in \([0,1/16]\) since \(|G|\le e^{T/100}\).
At the trivial character \(F_i=1\), so \(M_i\ge1\).
[Lean proof of the expansion, product orthogonality and tail bound](ShortMomentModulus.lean)

## Weak votes with hashed dictionaries

Take \(\gamma=1/(100000T)\) and \(\delta=\gamma/4\).
The vote library contains constants, the modular suffix tests of the
previous cubic argument, and sign votes obtained from hashed dictionary
membership. All negations are included. A modular suffix test compares
the address to a fixed pivot and the phase of a fixed product character
to an integer threshold. In units of \(2\pi/2^{m_*}\), that phase is
the ordinary modulo-\(2^{m_*}\) weighted sum of the residues, each
shifted by \(m_*-m_j\).

A hashed dictionary chooses a linear map
\(h:\mathbb F_2^n\to\mathbb F_2^s\) and a set of at most \(T\)
output keys, with \(s=\lceil\log_2(T/\delta)\rceil\).
Use the identity on \(n\) bits when \(n\le s\). To see why these votes
are sufficient, fix a distribution \(\lambda\) on \(A\)
and suppose all votes have signed edge of magnitude less than \(\delta\).
Every Boolean test corresponding to a vote then has signed weighted
sum of magnitude less than \(\delta\), by averaging its sign vote
and the constant \(+1\) vote.

Let \(H\) contain at most \(T\) points all of the same sign.
Use keys \(h(H)\). Distinct input points collide under a uniformly
random binary matrix with probability \(2^{-s}\). Each row has a
uniform dot product against their nonzero difference, independently
of the other rows. For the identity the collision probability is
zero. The expected weight of false hits outside \(H\) is at most
\(T2^{-s}\le\delta\). Some matrix therefore achieves this bound.
Every point of \(H\) hits. The signed sum of the membership test
has magnitude at least \(\lambda(H)-\delta\), implying
\(\lambda(H)<2\delta\). Splitting by sign shows that every set of at
most \(T\) points has mass less than \(4\delta=\gamma\).

Trim all points with \(\lambda_x>\gamma/T\). There are fewer
than \(T\) of them and their total mass is less than \(\gamma\).
Set \(p_x=T\lambda_x\) on the remaining points and zero on the
trimmed ones. Thus
\[
 p_x\le\gamma,\qquad
 \sum_x p_x\le T,\qquad
 \sum_x p_x^2\le T\gamma,\qquad
 \sum_{x:s_x=1}p_x>T/3.
\]
The last inequality uses the constant vote. Removing the heavy
points changes any scaled signed test sum by at most \(T\gamma\).

The original suffix argument now applies with one error term.
Write \(\phi_x\) for the character angle of \(v_x\). By summation
by parts using its residue thresholds, the sine sum over any suffix
has magnitude at most \(16T\gamma<1/100\). The checked phase
estimate in the previous proof gives
\[
 |F_i(\theta)-|F_i(\theta)||\le |F_i(\theta)|/4.
\]
For a positive pivot, taking real parts in the orthogonality sum
and using (4) yields
\[
 \sum_\theta \cos(\phi_i)|F_i(\theta)|
 \le M_i/4+1/16\le M_i/3.
\]
The factor added at this pivot has modulus at most
\(1-p_i(1-p_i)(1-\cos\phi_i)\). Therefore it decreases the sum
of moduli by at least \(p_i M_i/4\). Negative pivots do not increase
it. Starting with \(|G|\) and multiplying these factors gives a final
sum below \(|G|\exp(-T/12)<1\). This contradicts the contribution
of the trivial character. Hence every distribution has a vote
with signed edge at least \(\delta\).

The accepted Fourier suffix argument is due to uwe-schwarz.
Here its exact modular exclusion is replaced by a bound on
the mass of the modular collisions. The hash matrix and its keys
are chosen separately for each vote. The circuit receives no
probabilities, witness table or membership oracle as inputs.
[Accepted starting point](https://opengoat.com/c/pnp/t/e08dc2995f69b46c1f85b7a0d8e14d9e2c4f7a002767ba37912e93fcd96491e3.json)

## Gate accounting

Exponentially reweighting a point by \(e^{-\delta s_x h(x)/2}\)
after a vote \(h\) multiplies total weight by at most
\(\cosh(\delta/2)-\delta\sinh(\delta/2)\le e^{-\delta^2/4}\).
Starting at weight one per point, \(O((1+\log N)W^2)\) rounds
suffice to reduce total weight below one. An incorrectly signed
or tied vote sum would contribute at least one, so a strict majority
computes \(f\). An adder tree computes the majority in linear
size, since the \(j\)-th level has \(O(L/2^j)\) adders of width
\(O(j+1)\) for \(L\) votes.

One modular vote reuses the \(S\) feature wires. For feature \(j\),
multiply by its hardwired coefficient modulo \(2^{m_j}\) with
\(O(b_jm_j)\) gates. Shifting to the common modulus changes only
the wiring. The sum, two comparisons and output sign then give
\(O(n+m_*\sum_j b_j)\) gates in total.

To evaluate a hashed dictionary, the matrix uses \(O(ns)\) XOR
gates. Split its output into chunks of length at most
\(\lfloor\log_2 T\rfloor\). Since \(s=O(1+\log T)\) there are only
a constant number of chunks. For each chunk of length \(w\),
compute every equality test on its \(w\) wires by extending a
prefix conjunction tree, which takes \(O(2^w)\) gates. Each key
uses one conjunction of its chunk tests. An OR over the keys
completes membership, for \(O(T+ns)\) gates total. The identity
case has no matrix cost and has at most as many chunks.
Together these bounds give (1).

## A gate threshold for high-order exact moments

Take the \(D=\sum_{j\le d}\binom nj\) conjunctions for
degree-\(d\) moments. Their shared evaluation costs \(O(nD)\).
Let \(d_n\) be the largest \(d\) with
\[
 D\le 2^{n/3}/n^{11/6}.
\]
For large \(n\), \(d_n/n\to\alpha_*\), where
\(h_2(\alpha_*)=1/3\) and \(0<\alpha_*<1/2\). Indeed, binomial
entropy estimates imply convergence, and \(D(d+1)/D(d)\)
stays bounded near \(\alpha_* n\). Hence \(D\) at \(d_n\)
is within a constant factor of the displayed threshold.

For this family, (2) gives \(O(2^n/n^{3/2})\) gates for every
reachable profile on every domain. This is below the project's
\(\lfloor2^n/(64n)\rfloor\) budget for all sufficiently large \(n\).
The earlier \(O(D^3 n^5)\) gate estimate at the same order
is \(O(2^n/n^{1/2})\), which did not give this conclusion.
The limiting order fraction \(\alpha_*\) is unchanged.
The result gives no superpolynomial lower bound for unrestricted
circuits.

## Verification scope

The companion Lean file checks the product-character expansion
and the quantitative error bound for any finite family of integer
coordinates with a forbidden exact cancellation. It derives the
large-cardinality event from coordinate divisibility, bounds its
mass from independent Bernoulli weights and checks the contraction
with the resulting Fourier error. It also verifies finite weighted
hash selection from a pairwise collision bound. The binary-matrix
collision bound, the composed circuit theorem, the gate accounting
and the entropy application are proved above. With pinned Lean and Mathlib,
run `lake env lean /path/to/ShortMomentModulus.lean` to replay.
