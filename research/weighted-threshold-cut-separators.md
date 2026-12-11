# Strong correlation bounds for threshold circuits on ordered cuts

Fix a positive integer \(r\). Use the explicit safe four-state family from [Repeated-input separators](repeated-input-separator-cuts.md), on \(n=4^d\) pin bits and \(n+O(1)\) raw address bits. The joint decoder has \(O_r(n)\) monomials over \(\mathbb F_2\), of degree at most three at full rank two, or degree at most four at full rank one.

There are positive constants \(c_r,c'_r\) such that any circuit of wiring treewidth at most \(c_r n\), with at most \(r\) physical nodes per pin bit, has absolute correlation at most \(\exp(-c'_r n)\) with the label of **every** coherent cut on the uniform forced probes. The constants may also depend on the gate class. The depth and fan-out are arbitrary. The gate class includes unbounded AND/OR, arbitrary fixed bounded-fan-in functions, and all of the following gates:

- thresholds of real weighted Boolean inputs, with arbitrary weights;
- weighted congruence tests for a single residue, or for any fixed number of residue intervals, with arbitrary modulus;
- gates with a fixed upper bound on the sign rank of their matrices across all partitions of their input ports.

It follows that error at most \(1/128\) on uniform nonterminal addresses, uniform legal addresses including the terminal, or the full raw address cube of the construction requires treewidth \(\Omega_r(n)\). A planar circuit has size \(\Omega_r(n^2)\) when input nodes count as vertices. The quantitative correlation is on the forced probes. The extension of a cut on unused raw codes can be arbitrary. The same proof with a growing average occurrence budget gives the prior \(n\,2^{-O(r)}\) width scale at constant error, with constants for the enlarged gate class.

## Comparing two partial scores

Let the parties hold independent random inputs drawn from any finite product distribution between the parties. Each party computes a local score, in a totally ordered set, and they want to compare the two scores. At any transcript, the remaining inputs are restricted to a rectangle, so their conditional distribution is again a product.

Take a median of the equally weighted mixture of the two conditional score distributions. Each party sends a trit giving the relation of its score to the median, encoded in two bits. The comparison is determined whenever the parties report different sides or at least one reports equality. Let \(l_A,l_B\) be their probabilities of falling strictly below the median, and \(u_A,u_B\) the probabilities of falling strictly above it. Both \(l_A+l_B\) and \(u_A+u_B\) are at most one. The probability of continuing is at most
\[
l_A l_B+u_A u_B\le\tfrac12 .
\]
Apply the same rule on the new rectangle. Each continuing branch eliminates a score value of positive conditional mass, so the protocol terminates on its support. It is exact and uses at most eight bits in expectation, since the probability of continuing for \(j\) rounds is at most \(2^{-j}\). This calculation works for equal scores and atoms of any mass.

A real threshold is one comparison after the parties compute their partial weighted sums. To test \(A+B\equiv a\bmod M\), Alice reduces her score modulo \(M\) and Bob compares it with \((a-B)\bmod M\). For an interval \([l,u]\) of residues, take partial residues in \([0,M-1]\) and compare their sum with the endpoints of \([l,u]\) and \([l+M,u+M]\). A fixed number of intervals needs a fixed number of comparisons. All scores, medians and gate parameters are fixed by the circuit and the transcript. These are nonuniform communication protocols for a lower bound.

There is a second sufficient property. For every split of its input ports and every product distribution on the two port vectors, suppose a gate has a monochromatic rectangle of mass at least \(\delta>0\). The parties can test membership in that rectangle with two messages of one bit each. Membership ends the round with the gate value, and the other transcript branches preserve conditional independence. The same property applies after any further transcript. A sign-rank bound \(R\) gives \(\delta\ge 2^{-2R-2}\) by the weighted monochromatic-rectangle theorem of Hatami, Hatami, Pires, Tao and Zhao. Their Proposition 3.14 gives the associated expected-cost protocol. Threshold matrices and their large exact monochromatic rectangles were studied by Roychowdhury, Orlitsky and Siu. Here the rounds are composed across a wiring separator, including when previous values determine which operands the next comparison receives. [Weighted rectangles and expected communication](https://eccc.weizmann.ac.il/report/2022/079/download/#page=27) · [Triangular gates, Section IV](https://static1.squarespace.com/static/55bd6f4de4b01afc98144e62/t/576875946b8f5b9dff9ae119/1466463640398/Lower%2BBounds%2Bon%2BThreshold%2Band%2BRelated%2BCircuits%2Bvia%2BCommunication%2BComplexity.pdf#page=6)

## Composing the rounds across a separator

Restrict to the probes by fixing the non-pin address bits. For the circuit of treewidth \(w\), choose the weighted separator, two-coloring of the surviving components, and induced crossing matching from the [repeated-input construction](repeated-input-separator-cuts.md#a-separator-with-bounded-input-occurrences). The separator \(S\) has \(|S|\le C_r(w+1)\), and the induced matching has \(\ell\ge c n\) for a constant \(c>0\) depending on \(r\), provided \(w\) is below a sufficiently small constant times \(n\). Every live pin occurs only on its assigned side. This choice depends only on wiring and labels. Fix the other pins arbitrarily, so the live bits on the two sides are independently uniform. If a live variable has no physical input node, the isolated representative used in the separator argument gives it a side and the local evaluator ignores it.

Process the separator vertices in circuit order. Constants and inputs in \(S\) have fixed values. The predecessors outside \(S\) of the next separator gate are functions of one side's pins and the previously announced separator values. Thus their two local port vectors are independent conditional on the transcript. Use the relevant gate protocol to finish that separator gate. A gate with a fixed number \(q\) of comparisons can be scheduled as \(q\) successive tasks, padding with trivially completing tasks if the gate was decided early. A bounded-fanin gate can send all its port values in one round. After increasing constants, there are at most \(h=q|S|\) tasks, each round takes at most \(b\) bits, and each task finishes in its next round with conditional probability at least \(\delta\). The output can be sent with one more bit when it is local to one party. In particular, none of the dimensions or the precisions of the real weights enter \(b,q,\delta\).

Let \(Z_j=1\) if round \(j\) finishes a task, and put \(Z_j=1\) in every padded round after completion. If \(0<\theta\le1\), conditioning on the full transcript before round \(j\) gives
\[
\mathbb E[\theta^{Z_j}\mid\text{transcript}]\le 1-\delta+\delta\theta .
\]
The tower property raises the right-hand side to power \(L\) for \(\mathbb E[\theta^{\sum_{j=1}^L Z_j}]\). If \(L\delta\ge 2h\), use \(\theta=1/2\) and \(1-\delta/2\le e^{-\delta/2}\) to obtain
\[
\Pr[\text{unfinished after }L\text{ rounds}]
\le 2^h(1-\delta/2)^L\le \exp(-\delta L/8).
\]
This bound relies on conditional progress at each transcript, and accommodates arbitrary dependence among gate values. The two parties' real scores can themselves be highly nonuniform.

Truncate after \(L\) rounds, using a fixed default output on unfinished transcripts. The truncated computation has at most \(2^{bL+1}\) rectangle leaves. On the live rectangle the forced sign is the Walsh–Hadamard matrix up to row and column signs, as in the previous proof. Consequently the absolute correlation of the original circuit is at most
\[
2^{(bL+1-\ell)/2}+2\exp(-\delta L/8).
\]
For example, take \(L=\lfloor(\ell-1)/(2b)\rfloor\). Choosing \(w\le c_r n\) with \(c_r\) sufficiently small makes \(h\le\delta L/2\). The exponential estimate holds for each fixing outside the matching, using the same constants, and therefore holds under uniform pins. The forced probe set has mass at least \(1/32\) under each stated address convention, which proves the constant-error lower bound. The treewidth-to-size step uses the usual planar separator theorem. [Planar separators](https://www.cs.princeton.edu/courses/archive/fall06/cos528/handouts/appplanar.pdf)

Under the average copy bound, the original removal of variables with more than \(16r\) physical occurrences followed by component coloring still supplies a matching of size \(n\,2^{-O(r)}\), with a separator of size polynomial in \(r\) times \(w+1\). Substituting these two parameters into the transcript bound yields the asserted scale at constant error.

## Arbitrary residue sets can need more communication

For an odd prime \(p\), let each party choose its partial unweighted count independently and uniformly from \(0,\ldots,p-1\), realized by strings of length \(p-1\) of the form \(1^a0^{p-1-a}\). Consider the gate whose accepting residues modulo \(p\) are zero and the nonzero quadratic residues. Write \(\chi\) for the quadratic character, with \(\chi(0)=0\). The sign matrix is \((\chi(a+b))_{a,b}\) plus a permutation matrix correcting the zero entries. The first matrix has operator norm \(\sqrt p\). Its row inner products are \(p-1\) on the diagonal and \(-1\) elsewhere. For distinct rows \(a,a'\), the substitution \(z=(a+b)/(a'+b)\) bijects the summation over \(b\ne-a'\) with the field excluding 1, and the character sum is therefore \(-1\). The sign matrix has operator norm at most \(\sqrt p+1\).

The same rectangle calculation bounds the correlation of any protocol using \(B\) bits by \(2^{B/2}(\sqrt p+1)/p\). Constant correlation requires \(B=\Omega(\log p)\). Truncation by Markov's inequality implies that every exact protocol has expected cost \(\Omega(\log p)\) under this product distribution. Hence a constant-round-success bound of the above kind cannot cover arbitrary symmetric gates or arbitrary unbounded residue sets. The count distribution is allowed because the local vectors after restriction to a transcript rectangle may have dependencies between ports on the same side.

## Verification

Lean checks the product-mass comparison bound in the presence of median atoms and the weighted lower-tail inequality for an arbitrary adapted success process. The spectral argument, wiring simulation, and their composition are written proofs. [Lean](AdaptiveSeparatorTail.lean) · [Axiom audit](adaptive-separator-tail-audit.log)
