# A sharp one-endpoint formulation of the 3-SAT circuit question

The model is finite distributions of fan-in-two AND/OR/NOT circuits,
with arbitrary nonnegative masses summing to one. The distribution is
independent of the input. The error bound is pointwise on a promise.

## The 3-SAT consequence

Write \(N=2M-1\) for the critically padded checkpoint input length,
where \(M=2^r\). The one-NOT boundary error is

\[
  \epsilon_0=\frac{M-1}{2M}.
\]

For a fixed polynomial-size verifier family for 3-SAT, the following
is equivalent to \(NP\subseteq P/\mathrm{poly}\). Every prefix query
has a distribution of polynomial-size one-NOT circuits with error at
most \(\epsilon_0\) on its checkpoint promise, and error at most
\(\epsilon_0-1/M\) at the all-zero word. The polynomial is uniform
over lengths and prefix positions. The forward conversion gives
\(2M\) equally weighted seeds. For an exact \(r\)-NOT completion of
size \(s\), the constructed samples cost at most \(3(s+r)+8\) gates.

The reverse conversion applies to any finite support. With the
displayed one-endpoint gain it fixes at most
\(64(N+1)M^2(M+1)^2+1\) samples and reconstructs a small exact
completion at the critical budget. Its NOT transcript determines a
viable next witness bit. Composing those prefix choices gives a
satisfying assignment whenever one exists. The class equivalence
and the implication from a superpolynomial lower bound to \(P\ne NP\)
are formalized in Lean.

## Exact compilation at the boundary

For each sample, write \(R_j\) for its nondecreasing NOT transcript
rank and \(F_j\) for its output bit. Fixed thresholds of \(R_j\) and
\(R_j+F_j\) are computed by small monotone circuits. Fix \(L\) samples
with at most \(e\) mistakes on each promised input, and set
\(w=L-2e>0\), \(A=\sum_j R_j\), \(B=\sum_j(R_j+F_j)\).

Suppose the promise has a true lower anchor \(l\) and an upper bound
\(u\), and \(B(u)-B(l)<Dw\). Put
\(\alpha=B(l)-(L-e)\ge0\). Use the rank
\(\min(D,\lfloor\max(A-\alpha,0)/w\rfloor)\).
In an ordinary bin \(i<D\), the shifted guard compares \(B\) with
\(\alpha+iw+L-e\). The lowest bin is entered by all points with
\(A<\alpha\). A promised point in that region must have true label
because \(B\ge B(l)\). Any promised true value in the final bin
would give \(B\ge B(l)+Dw\), so the final bin can return false.
Tests of \(A\) and \(B\) implement the guards by AND and OR. This
gives a monotone parity score bounded by \(2D\) and compiles into an
exact completion with \(r\) NOT whenever \(D+1\le 2^r\).

The same fixed sample list can preserve both all promised error
bounds and the endpoint score difference. Apply the finite
exponential-moment estimate to the error tests and one extra
normalized endpoint statistic. If
\(\sigma=\mathbb E[(R+F)(u)-(R+F)(l)]<D(1-2\epsilon)\) and each
endpoint score difference is at most \(T=2^t\), reserve
\(\delta=[D(1-2\epsilon)-\sigma]/[4(D+T)]>0\).
It suffices to take \(n+1<L\delta^2/4\). The empirical score difference
is then below \(L(\sigma+2T\delta)\), while
\(D(L-2e)\ge LD(1-2(\epsilon+\delta))\).

If the anchors have target values 1 and 0, and sample \(j\) is
realizable with \(t_j\le t\) NOT, write \(e_l,e_u\) for its
distribution's two endpoint errors. The score difference obeys
\[
  \sigma\le \mathbb E[2^{t_j}-1]-1+e_l+e_u.
\]
At the universal boundary \((D+1)(1-2\epsilon)=2^t-1\), an
inverse-polynomial improvement in either endpoint, or an
inverse-polynomial deficit in mean NOT capacity, is sufficient.
In particular, for one NOT the latter deficit is the mass of samples
that can be realized with zero NOT. This is a quantitative constraint
on boundary schemes for any prefix query requiring large exact
critical completions.

## The endpoint improvement is numerically sharp

There are \(M-1\) ordered promised true-to-false pairs that include
both extremes for every verifier pair. Choose a saturated increasing
chain with all data rails zero through weight \(4m\), delaying the
data wires. There are at least \(4m\) other wires. Below the first
checkpoint, take the even-to-odd pairs. Between the checkpoints,
the zero data rails fail the one-hot test and the function is true
at odd weights. Take the odd-to-even pairs in this region, with
the last pair ending at weight \(4m+1\) to skip the second
checkpoint. Above it take the remaining even-to-odd pairs. Every
selected endpoint avoids both checkpoint layers, so its label is
promised regardless of the verifiers.

If the error on the promise is at most
\(\epsilon_0=1/2-K/(2M)\), with \(K=2^t-1\), and the gains at the
two extremes are \(\theta_0,\theta_1\), the expected number of
intact pairs is at least \((M-1)K/M+\theta_0+\theta_1\).
Every sample can have at most \(K\) intact pairs. Hence
\(\theta_0+\theta_1\le K/M\), even for circuits of unrestricted size.
For \(t=1\) the construction above reaches the full gain \(1/M\)
at the lower endpoint. For (M\ge4), the permitted gain is smaller than the original
error, so the improved endpoint still has positive error.

For the construction, let \(S=2R+f\) be the monotone score from an
exact critical completion and \(s_0=S(\mathbf0)\) its odd bottom
score. Put \(Q=2M\) and on old score level \(z\) set
\[
 A(z)=2\lfloor z/2\rfloor+2[z>s_0],\qquad
 P(z)=M-1+2(z\bmod2)+2[z=s_0].
\]
Both \(A\) and \(B=A+P\) are nondecreasing in \(z\),
\(A\le Q\), and \(0\le P\le Q\). For a uniform integer
\(j\in[0,Q)\), round both using the same offset,
\[
  a_j=\lfloor(A+j)/Q\rfloor,\qquad
  b_j=\lfloor(B+j)/Q\rfloor.
\]
The output is \(b_j-a_j\in\{0,1\}\), and \(a_j+b_j\in[0,3]\)
is its parity score. The identity
\(\sum_{j<Q}\lfloor(v+j)/Q\rfloor=v\) gives expectation \(P/Q\).
The rounded score's thresholds are preimages of old score
thresholds, yielding small one-NOT circuits. This has exactly
the advertised improvement on the entire bottom score fiber.

Changing only the weights of the old layer-only cyclic windows
cannot yield this endpoint gain whenever each layer contains a
promised representative of ordinary even-weight parity. The
outputs at those representatives would also approximate full
parity, with at most \(K\) drops per sample along the sequence of
weights. The \(M\) disjoint dropping pairs of full parity force at
least \(M-K\) errors per sample across the \(2M\) representatives.
At boundary error the total expectation saturates, forcing every
representative to have exactly \(\epsilon_0\) error. This argument
applies to wrappers whose output on those representatives agrees
with a negation-limited layer sequence, including the common-fill
cyclic windows. Arbitrary input-dependent distributions require a separate argument.
[Morizumi, Theorem 2](https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1799-13.pdf)

## Individual errors and the role of support

There is a size-free characterization for different error bounds
on different promised inputs. Write \(l(x)=1-\epsilon(x)\) for
promised positives and \(l(x)=0\) elsewhere. Write
\(u(x)=\epsilon(x)\) for promised negatives and \(u(x)=1\) elsewhere.
The maximum total weight
\(\sum_i[l(x_i)-u(y_i)]\) of ordered promised true-to-false pairs
must be at most \(K\). This is equivalent to the existence of
nondecreasing real \(A,B\) with \(0\le A\le K\) and
\(l\le B-A\le u\). For sufficiency take \(A(x)\) as the maximum
weight of a list ending below \(x\), including the empty list.
Appending a pair proves \(A(y)+l(y)\le A(x)+u(x)\) whenever
\(y\le x\). Take \(B(x)=\max_{y\le x}(A(y)+l(y))\).
For rational error bounds with common denominator \(Q\), flooring
both numerators preserves the integer bounds on their difference,
and common-offset rounding gives \(Q\) equal-weight samples.
The Lean development proves this rational criterion in both
directions, allowing arbitrary real masses in the lower bound.
For real error bounds, one can instead partition the unit
offset interval at the finitely many floor breakpoints and give
each interval its length as mass. The criterion allows arbitrary circuit sizes.

In the size-sensitive transfer, polynomial support provides a
separate route to very small strict gains. Exact comparisons of
the weighted \(A,B\) sums are nonnegative weighted thresholds of
the unary sample taps. Beimel and Weinreb's theorem compiles these
comparisons with polynomial size in the number of taps. Arbitrary
real weights on finitely many Boolean inputs can be replaced by
rational weights after shifting the cutoff strictly between
rejected and accepted scores. Thus the deterministic bin argument
works with exact real thresholds for some small circuits, even for
an arbitrarily tiny strictly positive deficit and polynomial support.
This observation is mathematical and uses the published threshold
theorem outside Lean.
[Beimel–Weinreb, Theorems 2.5 and 3.1](https://www.cs.bgu.ac.il/~beimel/Papers/monoIPL.pdf)

Dependence on support or inverse margin is necessary in general. In perfect bipartite matching on \(m\) vertices per side,
sample an \(m\)-tuple of proposed partners among \(U=m^m\) possible
tuples. A valid permutation is checked by the conjunction of its
edges and an invalid tuple outputs false. Mix with a constant true
output of mass \(1/2-1/(4U)\). This gives every input success at least
\(1/2+1/(4U)\) with small monotone samples. A polynomial-support
distribution of small monotone circuits with any positive
pointwise bias would give a small exact monotone matching circuit by
one weighted threshold. Rao's monotone matching lower bound rules
this out. This example concerns very small bias and the transfer
in general.
[Rao, revision 5](https://eccc.weizmann.ac.il/report/2026/129/)
