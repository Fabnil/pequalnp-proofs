# Near-linear query lower bound for mixed common preparation

There are \(M=2^n\) blocks, each with \(M\) rows of \(B=4M^2\) Boolean cells. The task at an \(n\)-bit block address is to decide whether that block has an empty row. A deterministic common setup, independent of the address, can adaptively interleave raw reads, relative \(\Sigma_2\) calls and polynomial zero tests. On a fixed existential witness, the universal test of a \(\Sigma_2\) call is an arbitrary width-\(r\) CNF in the raw table. The setup may take unrestricted time between calls, using an unrestricted common advice length. A decoder gets random access to that advice and then uses adaptive polynomial zero tests, including raw reads. With its advice and address fixed, the sum of query degrees on every path is at most \(d\). A relative \(C_{=}\mathsf P\) oracle call is a polynomial zero test in this model, with degree at most the raw read bound of its path-counting verifier. [Counting simulation](ordered-adaptive-algebraic-setup.md)

Let \(r,d\) be polynomial in \(n\), let each setup call have a witness of length at most \(s=\operatorname{poly}(n)\) where applicable and let each setup counting test have polynomial degree at most \(u=\operatorname{poly}(n)\). For each fixed \(0<\epsilon<1\), a setup that makes at most \(M^{1-\epsilon}\) total calls fails on \(M/\operatorname{poly}(n)\) addresses of one table for all sufficiently large \(n\). In fact every exact protocol needs at least \(M/\operatorname{poly}(n)\) calls on some table. Querying every block's empty-row predicate during setup with \(M\) relative \(\Sigma_2\) calls gives the matching exponent when the advice length is unrestricted. The decoder then only reads the addressed advice bit.

## Quantitative statement

Let \(2^\tau\) bound the number of candidate conjunctions of selected positive witnesses, including raw read units. Enumerate conjectured replies and chosen witnesses independently of the actual raw table. For a deterministic setup bounded by \(T\) calls, we may take
\[
\tau = (s+1)T+\lceil\log_2(T+1)\rceil.
\]
An undefined conjectured branch contributes no conjunction. Let \(q\) bound the sum of degrees of the counting tests on any one setup transcript. We may take \(q=uT\). Choose any positive integer \(W\ge\max(4(d+1),16(n+1))\). For all sufficiently large \(n\), the lower bound holds if
\[
A:=\tau+n(q+1)\ \le\ \frac{M}{2^{28}r^4W^2 n}.
\tag{1}
\]
In particular \(W\) depends on the decoder degree \(d\), while \(q\) enters only the numerator budget \(A\). The displayed tradeoff needs no separate polynomial bounds on the parameters. It implies \(r^4W^2\le M/(2^{28}n^2)\) since \(A\ge n\). In particular, \(rW=o(M)\), \(r\le M^{1/4}\) and \(\rho=o(1)\) in the estimates below. This allows exponentially many setup queries and also applies to decoders whose cumulative degree is larger than polynomial.

## Finding a short repair while preserving counting replies

Use the sparse base from the [two-search proof](ordered-adaptive-unrestricted.md). Put \(K=\lfloor M/(32rW)\rfloor\), \(N=KM\), \(\rho=W/B\), \(J=NB\) and \(\ell=\lceil\log_2(J+1)\rceil\). Draw independent Bernoulli \(\rho\) bits on these \(K\) variable blocks. Fix the other blocks with no empty rows. Independently mark each variable block live with probability \(\alpha=1/(4r)\). A repair is below the base \(X\) and agrees with it in every dormant block.

For at most \(2^\sigma\) width-\(r\) CNFs on at most \(J\) variables and a Bernoulli \(\gamma\) mask with \(2r\gamma\le1/2\), the weighted clause search has failure probability at most \(2^{\sigma+q\ell}(2r\gamma)^t\). If a candidate formula and a degree-at-most-\(q\) polynomial have a satisfying point below the mask where the polynomial is nonzero, they have one retaining at most \(q+t\) marks. The conclusion is simultaneous over the polynomials. The search expands each seed monomial at its first false clause by inclusion-exclusion on the positive literals. The paths first adding at least \(t\) fresh marks bound the bad probability. [Weighted search](ordered-signed-repair.md)

First condition on the live mask and the dormant bits of \(X\). Apply the weighted search to the live bits, which are still independent with probability \(\rho\). Take
\[
t_1=\left\lceil\frac{\tau+q\ell+n+10}{n}\right\rceil,
\qquad p=q+t_1.
\]
For large \(n\), \(2r\rho\le 2^{-n}\), so the failure probability is at most \(2^{-n-10}\). A feasible nonzero pair \(C,P\) therefore has a guide that retains at most \(p\) marks on all live blocks combined.

Next condition only on \(X\). Enumerate protected sets \(U\) of at most \(p\) original marks. Substituting one erasure variable per block complements unprotected original marks when their block is erased. The new CNF still has width at most \(r\), the polynomial still has degree at most \(q\), and the family of CNFs has description bound \(\sigma=\tau+p\ell\). The actual guide corresponds to erasing the entire live mask with its own retained marks protected. The weighted search on erasures below the Bernoulli \(\alpha\) live mask uses
\[
t_2=\tau+(p+q)\ell+n+10,
\qquad D=q+t_2.
\]
Here \(2r\alpha=1/2\), so the failure probability is again at most \(2^{-n-10}\). Thus every feasible nonzero pair has a repair changing at most \(D\) live blocks. The two failures were bounded after different conditionings and are combined in the joint experiment.

## Simultaneous row restriction and setup transcript

Use the [downward row lemma](ordered-mixed-query-rounds.md) with row budget \(H=\lfloor\alpha N/16\rfloor\), applying it to every candidate conjunction after substituting any \(D\) variable blocks to fixed assignments of at most \(2MW\) marks per block. With such choices fixed, unmodified bits still have the Bernoulli product distribution. The lemma applies since \(4Nr\rho/(1-\rho)\le1/[32(1-\rho)]\). The logarithm of the number of choices is at most
\[
\tau+\log_2(D+1)+D\bigl(\log_2 K+2MW\log_2(MB+1)\bigr).
\]
For \(n\ge1\), \(\ell\le7n\) and \(p\le\tau/n+8q+12\), giving \(D\le96A\). The logarithm above is at most \(1500AMWn\). For sufficiently large \(n\), \(H/[r(2r+1)]\ge M^2/(24576r^4W)\). Condition (1) makes the choices cost less than half this exponent. The simultaneous failure probability is therefore \(o(1)\). The same condition implies \(D\le\alpha K/16\) and \(q<\alpha K/8\) for large \(n\).

Choose a base and mask on which both repair and row estimates hold. We may require every variable block to have at most \(2MW\) marks, at least \(\alpha K/2\) blocks to be live, at most \(\alpha K/16\) blocks with an originally empty row and at most \(\alpha N/16\) rows with weight below \(W/2\) or above \(2W\). Standard binomial tails give the first two properties with probability \(1-o(1)\), since \(\alpha K=\Omega(M/(r^2W))\) and (1) gives \(r^2W=O(\sqrt M/n)\). The expected fractions for the last two failures are bounded by \(Me^{-W}\) and \(2e^{-W/8}\), both \(o(\alpha)\) since \(r\le M^{1/4}\) and \(W\ge 16(n+1)\). These bounds suffice by Markov's inequality.

Run setup maintaining a nonempty feasible domain of live repairs that satisfy the accumulated witness conjunction \(C\) and a nonvanishing polynomial \(P\). For a quantified call, select a positive witness when one is feasible, otherwise its no reply is forced. Raw reads can be handled as width-one quantified calls with no witness. At a zero test choose a feasible nonzero branch when one exists and multiply \(P\) by its queried polynomial. Otherwise the zero reply is forced on the current domain. At the end the whole setup transcript and advice agree on the final domain. The bounded repair property gives a feasible repair with \(P\ne0\) that changes at most \(D\) blocks. Freeze these blocks. Outside the changed blocks the repaired table is \(X\), so the simultaneous row property guarantees a set of freely downward rows off the frozen blocks, leaving at most \(H\) other rows excluded.

Start with at least \(\alpha N/2\) live rows. Discard changed blocks, blocks with originally empty rows, abnormal rows and rows excluded by the downward lemma. At most \(\alpha N/16\) rows are lost at each discard. At least \(\alpha N/4\) rows remain. There are at least \(\alpha K/8\) distinct blocks with at least \(\alpha M/8\) such rows apiece. Indeed blocks with fewer such rows can contain at most \(\alpha N/8\) of the good rows in total, and each other block has at most \(M\) rows. Set \(m=\lfloor W/2\rfloor\). In every one of these \(k\ge\alpha K/8\) blocks leave all originally marked slots free on \(m\) good rows, keeping every other bit equal to the repaired table. This fits for large \(n\) and we can do it jointly because the downward set is free under every deletion. Each free row has at least \(m\) free slots. The chosen repair is a point of this product cube where \(P\ne0\). Every point of the cube with \(P\ne0\) gives the chosen setup transcript.

## Degree lower bound across the decoder addresses

Fix the common advice. Visit the \(k\) decoder addresses in turn while maintaining a nonzero polynomial on the product cube, starting from the setup polynomial \(P\). For each query of a decoder follow a nonzero branch if it is feasible on the current polynomial's support and multiply by the query polynomial on that branch. Otherwise follow the forced zero branch. A raw read is a zero test of degree one. Each completed decoder costs at most \(d\) in degree. Each leaf fixes one output bit throughout the final nonzero support. After all addresses, there is a nonzero multilinear polynomial \(Q\) of degree at most \(q+kd\), supported on the product of the prescribed output fibers, if the protocol is correct.

On any one of the chosen blocks, a polynomial supported only on no empty row must vanish on the entire ball of at most \(d\) marks. Such a table cannot hit all \(d+1\) free rows. A polynomial supported only on some empty row must vanish on the ball of at most \(d\) holes. Each free row has more than \(d\) slots, and the fixed rows of that block are already nonempty. No nonzero polynomial of degree at most \(d\) can vanish on either ball. For the mark ball, the coefficient of each monomial of degree at most \(d\) is determined by the evaluations on subsets of that monomial. The hole case uses the substitution \(x\mapsto1-x\), which preserves degree and nonvanishing.

The individual degree lower bounds add. Expand \(Q\) into monomials in one block, with coefficient polynomials on all other blocks. Fix other blocks at any point leaving a nonzero polynomial in the first block. This local polynomial is supported on the required local fiber, so a coefficient of degree at least \(d+1\) in the first block is nonzero. That coefficient polynomial is supported on the other prescribed fibers, since off any of them the whole first-block polynomial is identically zero. Induction gives total degree at least \(k(d+1)\). Consequently \(q\ge k\), contradicting (1).

## Many errors on the same table

The leaf selection and the degree bound on \(Q\) do not assume correctness. Complement all the free slots of each block where the fixed decoder leaf says some empty row. In these oriented coordinates a block with fewer than \(m\) marks gives the opposite answer from its fixed decoder leaf. For a block whose decoder said no empty row, fewer than \(m\) raw marks leave some free row empty. For a block whose decoder said some empty row, fewer than \(m\) oriented marks mean fewer than \(m\) raw holes, so all the free rows remain nonempty. Complementation preserves the degree and nonvanishing of \(Q\).

Choose a nonzero evaluation of the complemented polynomial on a support of size at most \(q+kd\). Such an evaluation exists by taking an inclusion-minimal nonzero monomial coefficient. The table obtained by undoing the complements follows the prescribed transcript and decoder paths. At most \(\lfloor(q+kd)/m\rfloor\) of the chosen blocks can have \(m\) or more oriented marks. Since \(q<k\) and \(m\ge2(d+1)\), fewer than half the \(k\) blocks can give a correct answer. Thus one table incurs at least \(\alpha K/16\) erroneous addresses. More generally the same proof gives at least \(k-\lfloor(q+kd)/m\rfloor\) errors whenever that expression is positive.

## Number of possible random strings

Suppose a randomized protocol has polynomial resource bounds per random string and succeeds with probability greater than one half for every table and address. Take a fixed uniform string of \(b\) bits to supply all coins, including the decoder's, with unused bits ignored. Enumerating the \(L=2^b\) strings during deterministic setup costs \(L\operatorname{poly}(n)\) queries and stores \(L\) common advice strings. A deterministic decoder can run all the fixed-string decoders and take their majority, which is correct on every table and address. The new bounds are \(\tau,q,d\le L\operatorname{poly}(n)\) and \(r=\operatorname{poly}(n)\). Choosing \(W=L\operatorname{poly}(n)\) makes (1) hold whenever \(L^3\le M/n^c\) for a sufficiently large fixed \(c\). Hence the randomized protocol must use at least \(n/3-O(\log n)\) random bits.

For protocols whose setup can flag failure and whose successful advice is correct at all addresses, enumeration can stop at the first success and run only its decoder. Provided every table has a successful string, this gives the stronger bound \(b\ge n-O(\log n)\) when all per-string resources are polynomial and the decoder is deterministic.

[Lean](OrderedBlockDegree.lean) verifies the finite coefficient argument for disjoint cylinders and the low mark-count ball with coefficients in any additive commutative monoid. The probability and oracle lower bound are written proofs. [Axiom audit](ordered-block-degree-audit.log)
