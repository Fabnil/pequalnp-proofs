# From pointwise approximation to exact circuits at a fixed negation budget

Use fan-in-two AND and OR gates, unary NOT, and free input constants.
A randomized circuit is a finite distribution over deterministic circuits,
with real nonnegative weights of total one. The distribution is independent
of the input. A promise specifies the inputs on which the error is bounded.

## The transfer

Let \(K=2^t-1\). Suppose the samples have size at most \(s\), use at
most \(t\) NOT gates, and have pointwise error at most \(\epsilon\) on
the promise. Fix a nonnegative integer \(D\) with

\[
 (D+1)(1-2\epsilon)>K.
\]

Define \(\delta=((D+1)(1-2\epsilon)-K)/(4(D+1))\). There is a completion
with a nondecreasing integer score \(S\) of range \([0,2D+1]\)
whose parity is the completion. Write \(L\) for any integer with
\(n<L\delta^2/4\), and \(U=L2^t\). Each threshold of \(S\) has a
monotone circuit of size at most

\[
 a=3\bigl(U(s+t)+U(U-1)\bigr)+2.
\]

The completion itself therefore has an exact circuit using at most \(r\)
NOT gates and at most \((2D+1)a+6D+2\) gates whenever \(D+1\le 2^r\).
The bound holds for any finite support size.

To prove this, fix \(L\) samples that have at most
\(e=\lfloor L(\epsilon+\delta)\rfloor\) mistakes at each promised
input. Apply the finite exponential moment estimate to the centered error
indicator at each promised input, then bound the sum of the bad weights
over all \(2^n\) possible inputs. The strict margin implies
\(w=L-2e>0\) and \(LK<(D+1)w\).

For sample \(j\), let \(R_j\) be the binary number formed by the
inputs to the NOT gates in topological order. Both \(R_j\) and
\(R_j+F_j\) have monotone threshold circuits of size at most \(s+t\).
These follow by freezing the NOT gates to compare their input
transcript with a fixed rank, using the output as the tie bit for
\(R_j+F_j\). Thus all thresholds of \(A=\sum_jR_j\) and
\(B=\sum_j(R_j+F_j)\) are small monotone circuits. For the rank
\(E=\lfloor A/w\rfloor\), we have \(E\le D\). Its guard at rank \(i\)
is the monotone circuit

\[
 [A\ge(i+1)w]\ \lor\bigl([A\ge iw]\land[B\ge iw+L-e]\bigr).
\]

On the \(i\)-th bin a promised true value has at least \(L-e\) true
votes, and a promised false value has at most \(e\). Since the bin
width is \(w=L-2e\), the guard agrees with the target there. Away from
the promise the guard at rank \(E\) defines a completion. The even
thresholds of \(S=2E+f_{\mathrm{completed}}\) are rank tests and the
odd thresholds are guards. A single unary inverter supplies the
negated rank thresholds needed by the exact circuit. The construction
never has to test whether an input is promised.

For a total function with \(d>0\) maximal chain descents and
\(1\le K\le d\), the optimal unrestricted-size pointwise error
is \((d-K)/(2d)\). At this error, take \(D=d\); the sampling margin
is \(K/(4d(d+1))\). Thus polynomial-size samples at the optimum give
a polynomial-size exact circuit at the minimum deterministic NOT
budget. When \(d+1=2^r\), the converse follows by compressing the
score extracted from an exact \(r\)-NOT circuit. The chain lower bound
for the optimum follows from Morizumi's argument.
[Morizumi, Theorem 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1799-13.pdf)

## A one-NOT formulation of the 3-SAT circuit question

For two-checkpoint promises, take the padded input length \(N=2M-1\)
with \(M=2^r\), and put \(D=M-1\). The two verifiers describe the
two possible values of the next witness bit. At an input prefix
where both values are viable, either branch is allowed. At a
solvable prefix with only one viable branch, the promise forces
the correct choice. A critical exact completion allows reading
this bit from its NOT transcript. Repeating the prefix operation
gives a satisfying witness whenever one exists.

At a single NOT gate, use pointwise error

\[
 \epsilon_M=\frac12-\frac1{2M}-\frac1{4M^2}.
\]

The transfer above uses \(L=256NM^4+1\) and gives an exact
\(r\)-NOT completion. In the reverse direction, an exact
\(r\)-NOT completion gives a distribution at error at most
\(\tfrac12-\tfrac1{2(M-1)}\le\epsilon_M\). Both conversions
preserve polynomial size. This works for any critical padding
of the prescribed form, with the same bound for all prefix positions.
Lean checks the equivalence between \(NP\subseteq P/\mathrm{poly}\)
and polynomial-size one-NOT approximations at \(\epsilon_M\)
on the prefix promises of a fixed polynomial verifier family for
3-SAT. A superpolynomial lower bound for that family therefore
implies \(P\ne NP\).

## The strict boundary with exact feasibility

For any monotone \(h\), take the two-bank Boolean function from
the matching separation with one drop. Prepend \(D-1\) filler drops
using a phase bit and an independent parity block. The resulting
function has exactly \(D\) drops. At a fixed raw projection of \(x\),
there are \(D\) ordered drops below it if \(h(x)=1\), and one
above it if \(h(x)=0\). Thus any parity score bounded by \(2D+1\)
has a monotone threshold computing \(h\) after projection.

If \(h\) has small ordinary circuits, the two-bank score uses at
most two rank increments, so after adding the filler drops the
combined score ranges up to \(2(D+1)\). Compressing that score yields
small \(t\)-NOT samples at
\(\epsilon=\tfrac12-K/(2(D+1))\) when \(K\le D+1\).
Below this value by an inverse-polynomial margin, the transfer of
the first section would give a small monotone circuit for \(h\).
Taking \(h\) to be bipartite perfect matching supplies a size lower
bound. When \(D+1=2^r\), exact computation with \(r\) NOT gates is
feasible. At the same \(r\)-NOT budget small samples attain the
boundary error \(1/(2(D+1))\), while exact computation incurs the
monotone lower bound. This shows why the strict inequality matters
even on families that admit exact circuits at the chosen budget.
[Rao, revision 5](https://eccc.weizmann.ac.il/report/2026/129/)

## A restriction on monotone projections to the critical cube

An ordered sequence of \(q>0\) drops needs at least \(2q-1\)
strict ascents in Hamming weight. If every positive projection has
\(q_L\) drops below it and every negative projection has \(q_R\)
drops above it on \(N=2M-1\) bits, with \(q_L+q_R\ge M\), then
every negative projected word has weight at most one larger than
every positive projected word.

For perfect bipartite matching, consider uniform permutation graphs
as positives and complete bipartite graphs with one uniformly chosen
left vertex isolated as negatives. With \(m\) vertices on each side,
the edge marginals are \(1/m\) and \(1-1/m\), respectively. Each
original edge is needed by any monotone raw-wire projection that
separates these examples. A positive permutation using that edge
otherwise projects below the negative graph obtained by isolating
its left endpoint. A projection copying all \(m^2\) edges, possibly
with repeats and constants, has a difference of mean weights of at
least \(m(m-2)>1\) when \(m\ge3\). Hence this direct use of matching
cannot meet the saturated critical layout. The weight inequalities
and the finite averaging argument are checked in Lean. The
matching application uses the explicit marginals above.

## A refinement at equality from the two endpoints

The following refinement is a mathematical consequence of the
quotient argument. Suppose the promise forces \(f(\mathbf0)=1\) and
\(f(\mathbf1)=0\). With \(A,B,e,w\) as in the transfer, suppose
\(D>0\) and \(B(\mathbf1)-B(\mathbf0)<Dw\). Set
\(\alpha=B(\mathbf0)-(L-e)\), which is nonnegative because the bottom
is promised true. Use rank
\(\min(D,\lfloor\max(A-\alpha,0)/w\rfloor)\) and set the output of
the last bin to zero. The earlier bins use the shifted guard
thresholds. The lowest bin always satisfies the lower rank test.
If \(A<\alpha\), the bound \(B\ge B(\mathbf0)\) forces every promised
point there to be positive. For a promised positive in the last
bin one would have \(B\ge\alpha+Dw+L-e=B(\mathbf0)+Dw\), which
contradicts the strict span bound. These shifted thresholds again
give a polynomial-size exact completion with rank at most \(D\).

At the universal boundary \(K=(D+1)(1-2\epsilon)\), the expectation
of the difference of endpoint scores \(R_j+F_j\) is at most
\(K-(1-2\epsilon)=D(1-2\epsilon)\). If either endpoint beats the
worst-case error by \(\theta>0\), or if the mean actual NOT-rank
span is below \(K\) by \(\theta\), the expected difference has an
additional deficit of at least \(\theta\). The same sampling
argument can include this normalized endpoint difference as one
extra statistic and preserves the deficit for
\(\delta<\theta/(K+1+2D)\). Thus an inverse-polynomial deficit
lets the exact transfer work at the boundary as well. The formal
modules for this package establish the strict-margin theorem;
this endpoint refinement is given here as an algebraic proof.
