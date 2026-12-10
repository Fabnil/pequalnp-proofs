# Shared forced readout on sixteen states at joint degree three

For every language in \(\mathsf{NP}\) there is one uniformly described safe graph per input length, on the same sixteen numerically ordered binary states. Every transition output bit has joint multilinear degree at most three over \(\mathbb F_2\) in the clock and state. A fixed projection placing the raw input in the high clock field gives a probe whose label is that language's decision bit in every coherent cut. The graph has a single start and the top state as its only taboo. Its full product has rank two. The width is independent of the input length.

The sixteen-state construction uses the [eight-state pure-cubic scan](pure-cubic-eight.md). Across different input blocks, the extra high bit transports a hypothetical rejection permanently to the taboo. The finalizer and the shared quantifier order are part of the transition description.

## Clock and bit formulas

For fixed raw input \(x\), write the candidate as \(a\), consisting of the nondeterministic witness and a proposed gate trace of a fixed verifier circuit. The quadratic Boolean equations \(P_i(x,a)=0\), \(1\le i\le h\), check the gate trace and acceptance. The gate equations and final test have \(O(h)\) monomials in total when each verifier gate has fan-in at most two. Set
\[
   Q(x,a,r)=\sum_{i=1}^h(r_i+r_0)P_i(x,a).
\]
There is a valid candidate exactly when \(x\) is accepted. Validity is equivalent to \(Q(x,a,r)=0\) for every challenge \(r\). Both the first and the last challenge in binary order have color zero.

The letter address in decreasing significance is
\[
 (x,z,s,a,\alpha,\beta,r,u_1,u_0).
\]
Within a single \(x\)-block do the ordinary scan \(z=s=0\), the reflected scan \(z=0,s=1\), and the finalizer throughout \(z=1\). The last two phases each have the same length as a scan. The old sign and scalar are
\[
 e=u_0+\alpha+\beta+s,\qquad
 j=Q(x,a,r)+1+u_0+\alpha u_0+\alpha\beta+s.
\]
Their values are defined throughout all phases. The scalar contributes the constant low bit of every map.

Write the state bits as \((b,A,B,C)\) in decreasing significance and put \(H=b+A+bA\), the OR of \(b,A\). The four outputs are
\[
\begin{aligned}
 b'&=b+z(b+H),\\
 A'&=(1+z)\big(AB+e(A+B)\big)+zH,\\
 B'&=(1+z)\big(AC+e(A+C)\big)+zH,\\
 C'&=j.
\end{aligned}
\]
The scan uses the old ordered map independently in each \(b\)-half, preserving \(b\). The finalizer maps an input to \(j\) if its value is below \(4\), or \(14+j\) otherwise. Both actions are nondecreasing on the full sixteen-state chain. During a finalizer the threshold bit \(H\) is preserved, since a state in \(\{0,1\}\) stays there and a state in \(\{14,15\}\) stays there. The last slot of each input block has \(s=\alpha=\beta=u_0=1\) and all challenge bits one, so \(j=1\). Thus the complete finalizer maps the lower threshold class to \(1\) and the upper class to \(15\). Both phases are used at a power-of-two boundary. Evaluating the decoder never requires comparing the clock with the last candidate or computing its validity.

The sign is affine. The two upper old outputs and \(H\) are quadratic, so the finalizer multiplexing has joint degree at most three. The bottom bit is state-independent and does not multiply \(Q\) by a phase selector. The only pure clock cubics are those of \(Q\); the upper coordinates can use mixed cubic terms. The number of clock bits, excluding the extra bit for the terminal layer, is \(n+|a|+h+7\), so the horizon is \(2^{n+|a|+h+7}\). The explicit ANF coefficient lists have \(O(h+1)\) entries, each using \(O(\log(n+|a|+h+2))\) bits for variable addresses.

## Forcing in one graph

Let \(F_x\) be the old ordinary scan product on eight states and \(I(q)=7-q\). The old scan has \(F_x(1)=F_x(0)\), which equals \(6\) exactly when \(x\) is accepted and is \(0\) otherwise. Also \(F_x(7)=F_x(6)=6\). The reflected scan has product \(I F_x I\). From either allowed block start \(0,1\), the two scans together finish at \(1\). A probe of old state \(6\) at the reflection boundary has suffix outcome \(1\) on acceptance and \(7\) on rejection.

Start the shared graph at \(1\) and declare only the final state \(15\) taboo. Each complete input block sends \(1\) to \(1\) and \(15\) to \(15\), and maps every state into \(\{1,15\}\). Thus any preceding or following blocks preserve these designated endpoints, the graph is safe, and the full product has rank two. For the probe use state \(6\), with \(x\) unchanged in the clock field, \(z=0,s=1\), and all lower bits zero. On acceptance the actual trajectory reaches it. On rejection its suffix goes to \(7\) after reflection, then to \(15\) after the finalizer, then stays in the designated taboo through every later block. These two witnesses force the label in every coherent cut.

## Application to bounded-read lower bounds

Use the powered-expander edge quadratic of the [read-k construction](expander-cut-read-k.md) as the verifier output. There are \(p=2|E|\le nD\) auxiliary gate bits in its trace and \(h=p+1\) checks. This gives a single sixteen-state cubic graph with \(O(nD)\) clock bits and \(O(nD\log(nD))\) bits of explicit coefficient data. In particular for fixed \(k\) the clock length and the number of coefficient entries are linear. The lower bounds for read-\(k\) approximation on uniform raw inputs transfer directly, since fixing the extra probe address bits neither adds queries nor increases the size of a program. The shift and table constructions therefore have an explicit low-degree physical counterpart.

For this quadratic verifier there is also an ordinary polynomial-size cut circuit, obtained by computing the actual trajectory at any queried layer. Evaluate the unique true gate trace and \(q(x)\) directly. In either scan, whether an earlier candidate was valid is determined by the necessary output bit and the lexicographic comparison with that true trace. The scan product before the current candidate is consequently on one of the designated rails. The first candidate can use its exact initial alias state, which is determined by the scan and \(q(x)\).

With \(x,a\) fixed, the challenge color is an affine Boolean form in \(r\). A full low cube of challenge bits has a packet product determined by its affine offset. Keep the two eight-state product tables for offsets \(0,1\). If the next variable has coefficient \(c\), the larger cube concatenates the earlier tables with offsets \(v,v+c\) in that order, for each \(v\). This computes all low-cube products in polynomial time. A binary prefix of the challenge cube splits into at most \(h+1\) such low cubes with literal high bits. Their offsets follow from the affine coefficients, so the same tables and the last at most three raw steps evaluate a partial phase. There are only four modes per candidate. Finally, a query during the finalizer sees state \(1\) at its entry, and state \(j\) from the preceding clock slot after that. All preceding \(x\)-blocks return the actual start to \(1\). The resulting polynomial-time state calculation gives the forward-reachability cut, and can be unrolled into an ordinary polynomial-size circuit for each length.

## Ordinary cut synthesis at fixed width

A uniform polynomial-time compiler outputting exact cut circuits for all safe sixteen-state jointly cubic words would imply \(\mathsf P=\mathsf{NP}\). For each input length, generate the shared graph of that length from the fixed verifier, compile it, and answer each NP query by substituting its input bits into the probe. A universal polynomial bound on cut sizes gives \(\mathsf{NP}\subseteq\mathsf{P/poly}\) by the same projection, without compiling the cut.

The converses use the fixed-width ordered-word upper bound. Every element of the monoid of nondecreasing self-maps of sixteen states is aperiodic. Its iterates from any point form a monotone chain and eventually stabilize. The words taking a given queried state into the taboo are thus a star-free language over a fixed finite letter alphabet. On a succinct suffix, an atomic letter test uses polynomial time and concatenation existentially guesses a binary split address. A fixed star-free expression puts the backward cut in \(\mathsf{PH}\), with the graph description and query both as inputs. The graph is promised safe, so that backward cut contains the start. Under \(\mathsf P=\mathsf{NP}\), this gives a uniform polynomial-time compiler by unrolling the polynomial-time cut evaluator with the description fixed. Under \(\mathsf{NP}\subseteq\mathsf{P/poly}\), every fixed level of \(\mathsf{PH}\) has polynomial-size circuits: at each quantifier block hardwire the inner circuit into a circuit-SAT or coSAT instance, and use the assumed polynomial-size circuits for those languages. Fixing the graph description in that evaluator gives the desired nonuniform cut size bound. These equivalences hold even with the exact full-product rank-two promise, one start and just the top forbidden state. [Schützenberger's theorem](https://www.mimuw.edu.pl/~bojan/20142015-2/alg/3-the-schutzenberger-theorem/from-aperiodic-to-star-free)

[Lean](SharedCubicSixteen.lean) checks the bit formulas and numerical order, the last low scalar, the letter and full-word ranks, the block table, and the paired reachability certificates across arbitrary other blocks. The verifier encoding, clock indexing and complexity consequences are proved in text. [Axiom audit](shared-cubic-sixteen-audit.log)
