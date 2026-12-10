# Carry-coded hardness of quadratic clock products

An ordered packet has one nondecreasing transformation per value of a clock label. The description gives the Boolean coefficients of the label and a lookup table for its transformations. Consider binary horizons and exact endpoint evaluation on a supplied start state. The following two restrictions still admit polynomial-time reductions from 3-colourability.

| Quadratic clock bits | Affine clock bits | Width | Maximum letter rank |
| --- | --- | ---: | ---: |
| Two | Two | 4 | 3 |
| One | \(O(\log N)\) | 5 | 4 |

Here \(N\) is the explicit description size. Every image is explicitly listable, and all clocks have polynomially many actual binary digits. All quadratic terms can be chosen bilinear between candidate and scan address bits. These give lower bounds in the packet model where one may use an arbitrary table from the label to an ordered map. The coordinate functions of a physical transition need not have joint degree two in clock and state.

The scalar construction has rank four for both alternatives of each scan profile. It rules out extending the forced-rank-two evaluator to an arbitrary fixed rank cap or simply removing the hypothesis on the two alternatives, unless \(\mathsf P=\mathsf{NP}\). It leaves the forced-rank-three case open. The two-bit construction already reaches NP-hardness at the next rank and with a constant number of affine forms. In both endpoint reductions the full product itself has rank one on satisfiable instances and rank two otherwise. The first reset coalesces all positive starting states and the zero state always stays zero.

## Encode affine tests as consecutive clock differences

Write \(y=(y_0,\ldots,y_{s-1})\) for scan address bits in increasing significance. For a list \(v_0(a),\ldots,v_{s-1}(a)\) of affine functions of a fixed candidate \(a\), taking values in an \(\mathbb F_2\)-vector space, put

\[
q(a,y)=\sum_{i=0}^{s-1}(v_i(a)+v_{i-1}(a))y_i,\qquad v_{-1}=0.
\]

If the carry of \(y\mapsto y+1\) is at index \(i\), the two clocks differ in exactly bits \(0,\ldots,i\). The sum telescopes to \(q(a,y)+q(a,y+1)=v_i(a)\). This uses ordinary binary increment, including its long carries. Every function \(v_i\) is supplied through explicit coefficients. A particular carry can be realised by fixing the lower bits to ones and its carry bit to zero while leaving every higher bit free. [Checked additive identity](OrderedCarryScanner.lean)

For a 3-colouring instance, let a candidate use two bits for each vertex. Reject the value \((0,0)\) at every vertex and equal values at each edge's endpoints. Each failed test is the vanishing of one affine pair \(\ell_j(a)\in\mathbb F_2^2\). A candidate is valid precisely when every \(\ell_j(a)\ne 0\). Graph 3-colourability is NP-complete. [Standard reduction](https://jeffe.cs.illinois.edu/teaching/algorithms/book/12-nphard.pdf)

## Two quadratic bits and four states

If there are \(m\ge1\) tests, take \(s=m+3\) and \(v_j=\ell_j\) for \(j<m\). Set the last three carry values to \((0,1),(1,0),(1,1)\). These dummy carries have nonzero differences. The last two coefficients of \(q\) are \((1,1)\) and \((0,1)\), independently spanning the two output dimensions. At a real carry \(j<m\) these two higher bits can therefore be chosen so that \(q(a,y)=0\). It follows that somewhere in the full increasing scan there are two consecutive zero values exactly when one real test vanishes. Indeed equal consecutive values imply that their difference vanishes, and every zero real difference admits the two higher bits that make both endpoints zero.

The state chain is \(0<1<2<3\). State 0 records an already accepted candidate, states 1 and 2 record the previous zero test as false and true, respectively, and state 3 records a warning. The scan uses the tables

\[
\begin{array}{c|cccc}
 &0&1&2&3\\\hline
q(a,y)=0&0&2&3&3\\
q(a,y)\ne0&0&1&1&3.
\end{array}
\]

Each is ordered and has rank three. Starting from state 1, the scan enters state 3 exactly when there are consecutive zeros. State 0 and state 3 are fixed during the scan. Put two phase bits between candidate \(a\) and scan address \(y\) in the clock. Phase 0 repeats \((0,1,1,1)\), phase 1 scans, and phases 2 and 3 repeat \((0,0,0,3)\). These phase letters are ordered idempotents of rank two. The first resets every unaccepted trajectory. The last accepts if there was no warning and preserves a warning otherwise. Starting from state 1 at the global first layer, the endpoint is 0 exactly when some candidate is valid and is 3 otherwise. Thus the endpoint decides 3-colourability with polynomial explicit data. No word boundary contributes an accidental warning because each candidate's scan starts with previous zero-test false.

## One quadratic bit and five states

List the coordinates of the tests as \(v_{2j},v_{2j+1}\), for \(0\le j<m\). They are scalar affine forms. Use \(2m\) real scan bits followed by \(d+2\) noise bits, where \(d=\lceil\log_2(2m+1)\rceil\). For the single quadratic bit \(Q(a,y)\), use the consecutive differences above on real bits. Its coefficients on noise bits are zero except for coefficient one on the last bit.

Add an affine tag \(T(y)\in\mathbb F_2^{d+1}\). To prescribe its consecutive differences on real carries, use distinct nonzero \(d\)-bit values \(\mu_0,\ldots,\mu_{2m-1}\). Its coefficient in real bit \(i\) is \((0,\mu_i+\mu_{i-1})\), taking \(\mu_{-1}=0\). Give the first noise bit coefficient \((1,0)\), the next \(d\) bits the last \(d\) coordinate basis vectors, and the final bit zero. The tag difference across every real carry \(i\) is \((0,\mu_i)\). Every noise carry gives a tag difference with first bit one. At a real carry the higher noise bits can change \((T(y),Q(a,y))\) by any vector because their coefficients in the combined label form a basis.

During clause \(j\), scan the full low cube once. Look for consecutive slots where the first has \(T(y)=0\), \(Q(a,y)=0\) and the second has

\[
T(y+1)\in\{(0,\mu_{2j}),(0,\mu_{2j+1})\},\qquad Q(a,y+1)=1.
\]

A match must use one of those two real carries, so its quadratic difference proves that one coordinate of \(\ell_j(a)\) is one. Conversely, if that coordinate is one, fix the carry bits for its index and choose the noise bits to make the first label \((0,0)\). The next label has the required tag and quadratic bit. Thus a match exists if and only if this clause passes. Each clause uses a separate full scan, so the scalar quadratic need not multiply a clause selector into its coefficients. The clause selector is part of the affine profile.

The chain is \(0<1<2<3<4\). State 0 records a globally accepted candidate, state 1 a match in this clause, states 2 and 3 remember whether the previous slot met the first condition, and state 4 records a failed candidate. For the current slot write \(P\) for the first condition and \(R\) for the second, and use \(b(P)=2\) when \(P\) and \(b(P)=3\) otherwise. The letter is

\[
(0,1,\ \,\text{if }R\text{ then }1\text{ else }b(P),\ \,b(P),4).
\]

Every such letter is ordered with rank exactly four. In a clause prephase use \((0,3,3,3,4)\); in a clause finish phase use \((0,1,4,4,4)\). These idempotents preserve an accepted answer or a failed candidate. They initialise the previous-slot bit to false and then keep the candidate live exactly when a match was found. At the beginning of a candidate use \((0,1,1,1,1)\), and at the end use \((0,0,0,0,4)\). Again these are idempotent.

The clock fields in decreasing significance are \(a\), a binary clause index, two phase bits, and \(y\). Reserve index zero for the candidate start; use indices \(1,\ldots,m\) for the actual clauses with prephase, scan and repeated finish; use all later indices for the candidate end. Choose enough index bits for at least one later index. Each field is used as stated over its full cube, with no need for a nonaffine alignment predicate. At the end, state 0 is reached exactly when a candidate passed every clause. The number of affine-profile bits consists of the clause index, two phase bits and \(d+1\) tag bits. It is \(O(\log N)\), with polynomially many tuples to tabulate. The bilinear coefficient table and binary address length are also polynomial in the instance size.

## One forced label in a safe graph

For either scanner write \(u\) for its maximum state (3 or 4). The full scan starts at state 1 and ends at 0 on yes inputs and \(u\) on no inputs. It fixes state 0. Add two high section bits. In section 0 run the original scanner. In section 1 repeatedly apply the router that sends every state less than \(u\) to \(u-1\) and fixes \(u\). This is ordered and idempotent. In section 2 run the same scanner conjugated by the order reversal \(i\mapsto u-i\). Use any ordered projection fixing 0 and \(u\) in section 3, for example the projection sending all other states to 0. Reflected letters keep their rank and remain ordered. The binary horizon is the full clock length.

The probe is state 0 at the first layer of section 1. Its suffix ends at \(u\) on yes inputs and 0 on no inputs. For a yes input the original start reaches the probe. For a no input the original start instead reaches \(u\) at that layer and stays there under the router and reflected scan. With terminal taboo \(\{0\}\), the graph is safe on both inputs. A coherent cut must include a reachable probe and cannot include a probe whose suffix reaches the taboo. Hence every cut gives the answer at that probe. Conjugating the whole graph makes the singleton taboo an upper interval if desired.

## One graph per input length

For each input length \(n\) of an NP language, construct a fixed polynomial-size circuit for its verifier with input bits \(X\) and candidate bits. Introduce gate variables and use fixed CNF constraints for gate consistency and output acceptance. The usual 3SAT-to-3-colouring construction with a named palette triangle is assignment-preserving at its literal vertices. Fix that graph once for the input length. Name the three allowed colours by the nonzero binary pairs, using two different pairs for the true and false palette vertices. Pin the palette and each input literal vertex to the desired pair. A vertex coordinate \(b(a)\) can be pinned to affine value \(p(X)\) by one more nonvanishing test

\[
\ell(X,a)=(1+b(a)+p(X),0).
\]

Taking \(X\) as extra most-significant clock bits, each input block now uses the same decoder with the appropriate pinned values. The quadratic bits remain bilinear in the high \((X,a)\) and low scan bits. The profile's nonconstant width is unchanged. All setup, including the verifier, graph and clock coefficients, is polynomial in \(n\). [Assignment-preserving graph construction](https://jeffe.cs.illinois.edu/teaching/algorithms/book/12-nphard.pdf)

Add one bottom state \(\bot\) as a permanent forbidden sentinel. All lifted scanner maps fix it and preserve the relative order of working states. At the beginning of each \(X\)-block reset every working state to the initial state 1. Then run the prefix, router and reflected sections. At the end use an ordered projection sending \(\bot\) and working state 0 to \(\bot\) and all other working states to \(u\). Three high section bits suffice for those five stages with repeated idempotent padding. The original start remains in the working states and passes every block safely. A negative probe reaches \(\bot\) and stays there through later blocks. A positive probe is reached from the common original start. The terminal taboo is the single state \(\bot\). Thus one graph on five states (two quadratic bits) or six states (one quadratic bit) forces the language at the fixed working probe state with its address obtained by concatenating \(X\), the routing phase code, and lower zero bits. Adding the sentinel increases the letter rank bound by just one. The full product has rank exactly two because the first reset coalesces all working states, their common trajectory is safe, and the sentinel remains fixed.

If the clock consists of \(k\) bits, the \(2^k\) transition addresses have length \(k\), and layer addresses can use \(k+1\) bits to include the terminal layer. The probe uses the zero terminal-address bit, the input bits and fixed remaining address bits. If there were polynomial-size circuits for coherent cuts for all these shared graphs, this projection would give polynomial-size circuits for every NP language. This is a statement about the cut size of a single graph per input length. The per-instance four- and five-state graphs already give the uniform evaluator obstruction.

Lean checks the additive carry identity, the ordered local tables, their ranks, the scan invariants, and the safe forced readout for arbitrary lists of candidates. The embedding of affine clause tests in binary clocks, the graph constructions, and the complexity statements are text proofs. [Lean](OrderedCarryScanner.lean) · [Axiom audit](ordered-carry-scanner-audit.log)
