# Average-case hardness of one forced cut probe

Let \(f_n:\mathbb F_2^n\to\mathbb F_2^{m(n)}\) have polynomial-size evaluation circuits and be strongly one-way against nonuniform polynomial-size circuits. Assume its nonempty fibers have sizes \(K_y\) with \(K_{\max}/K_{\min}\le n^{O(1)}\). There is a nonuniform family of safe four-state order-preserving graphs of product rank three. Each graph has a polynomial-size indexed decoder, polynomial address width, and one common length-dependent description. There is a distribution of probe addresses, efficiently samplable with the same advice, at which **every coherent cut has the same bit**. No polynomial-size ordinary Boolean circuit predicts that bit with inverse-polynomial advantage on infinitely many lengths.

## The graph and the distribution

Fix a global capacity \(t=O(n/\log(n+2))\) and a length-dependent hash \(h:\mathbb F_2^n\to\mathbb F_2^a\) such that each bucket \(B_{y,z}=f_n^{-1}(y)\cap h^{-1}(z)\) has at most \(t\) points. Choose \(a=\min(n,\lceil\log_2 K_{\max}\rceil+c)\) for a fixed positive integer \(c\), and use the identity if \(a=n\). Otherwise a fixed cap-good \(t\)-wise independent hash exists since the expected number of overfull buckets is at most \(2^{n+a}2^{-ct}/t!\) when testing whether a bucket has at least \(t\) occupants. Its coefficients are fixed advice, independent of the circuit being tested. [Bounded buckets and selection of the advice](syntax-pin-and-ordinary-cuts.md)

Compile each bucket into the linear span of its parity-extended sparse BCH syndromes. This support contains zero on every row, including empty buckets, and membership has a polynomial-size verifier on \(q=tn+1\) bits. From the canonical affine basis of the true support, decode each basis point and take the union of the resulting subsets. The affine basis spans the linear support because it contains zero in its affine span. Its decoded union is exactly \(B_{y,z}\) by independence of the syndrome columns. This is a polynomial-time computation with no extra verifier calls. [Sparse witness spans and recovery from a basis](sparse-witness-affine-span.md)

Put a row for every \((y,z,u)\), where \(u\in\mathbb F_2^n\). Use the canonical-property clock to force at its midpoint

\[
b(y,z,u)=\langle w_{y,z},u\rangle,\qquad
w_{y,z}=\begin{cases}\min_{\mathrm{lex}}B_{y,z},&B_{y,z}\ne\varnothing,\\0^n,&B_{y,z}=\varnothing.\end{cases}
\]

On an explicit trial affine support, the property decodes its basis, uses the lexicographic minimum of the union, and returns zero if decoding fails or the union is empty. On the actual support it computes the displayed bit. The midpoint wiring inserts the \((y,z,u)\) fields and constants. The clock address has \(m(n)+a+n+O((q+1)^2)\) bits. The family includes all rows, so safety and rank hold on malformed and unoccupied rows too. The sample draws \(x,u\) independently and uniformly from \(\mathbb F_2^n\) and uses the probe for \((f_n(x),h(x),u)\). The target is the character of the canonical bucket representative and can differ from \(\langle x,u\rangle\). [One forced probe for a canonical property](arbitrary-property-apex-order.md)

## Prediction gives inversion

Let \(\mu\) be the distribution of \((f_n(x),h(x))\) in the sample. Let \(\zeta\) instead sample \(y=f_n(x)\) and an independent uniform tag \(z\). Pointwise on rows over an image point,

\[
\mu(y,z)=\frac{|B_{y,z}|}{2^n},\qquad
\zeta(y,z)=\frac{K_y}{2^{n+a}},\qquad
\mu(y,z)\le \rho_n\zeta(y,z),\qquad
\rho_n=\frac{t2^a}{K_{\min}}.
\]

Both measures are zero over outputs outside the image. Since \(2^a\le 2^{c+1}K_{\max}\), the domination factor is polynomial. If the original fibers already have size at most a polynomial \(t\), the hash can be omitted, and the two row laws are identical with \(\rho_n=1\).

Suppose a size-\(g\) predictor has success \(1/2+\epsilon\) or better under \(\mu\) and uniform \(u\), where \(0<\epsilon\le1/2\). Let \(G\) be the occupied rows whose conditional success is at least \(1/2+\epsilon/2\). Since success is at most one on \(G\), averaging gives \(\mu(G)\ge \epsilon/(1-\epsilon)\), and hence \(\zeta(G)\ge\epsilon/((1-\epsilon)\rho_n)\).

Given \(y=f_n(x)\), sample one uniform \(z\), fix that row, and run the Goldreich–Levin Hadamard list decoder on the predictor as a function of \(u\). For every row in \(G\), the character of \(w_{y,z}\) has correlation at least \(\epsilon\). The decoder includes this word with probability at least \(1/2\), using \(\operatorname{poly}(n,1/\epsilon)\) time and predictor calls. Test the returned words by evaluating \(f_n\) and \(h\). Any validated word inverts \(y\). The inverter therefore succeeds with probability at least

\[
\frac{\epsilon}{2(1-\epsilon)\rho_n}\ \ge\ \frac{\epsilon}{2\rho_n}
\]

and has circuit size at most \(\operatorname{poly}(n,m(n),t,1/\epsilon)\,(g+\operatorname{size}(f_n)+1)\). Fixing the random tape by averaging gives a deterministic nonuniform inverter with the same success bound. The argument applies to arbitrary predictors at the sampled probes. Only the graph construction uses coherence to identify the target. [Goldreich–Levin, Lemma 1](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf)
