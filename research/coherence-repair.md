# Repairing a parity-path separator

Call a word legal when its target label agrees with even-weight parity. The graph has an edge between legal words when one bit is added. An endpoint separator labels every vertex reachable from the bottom by 1 and every vertex that reaches the top by 0. A coherent cut also respects every edge, including edges between vertices in neither endpoint set.

## A fixed endpoint separator can hide an arbitrary disjoint NP pair

Let \(P(z,u)\) and \(Q(z,v)\) be Boolean verifiers on two \(m\)-bit words, with \(m>0\). Suppose their existential languages on \(z\) are disjoint. Use \(8m\) bits, divided into four blocks \(D,A,B,C\) of \(2m\) bits, and any number of padding bits. Each block can encode an \(m\)-bit word using one true rail per pair. Write \(e(z)\) for this encoding, and suppress the all-false padding in the words below.

The target agrees with even-weight parity outside the closed weight interval \([2m,6m]\). Throughout this interval, legality requires that \(D\) be one-hot. At the three specified weights, the indicated witness block must be one-hot and its verifier must accept. The other blocks are unrestricted. The table gives canonical passing words.

| Weight | Canonical word and required verifier result |
| --- | --- |
| \(2m\) | \((e(z),e(u),0,0)\) and \(P(z,u)=1\) |
| \(4m\) | \((e(z),1,e(v),0)\) and \(Q(z,v)=1\) |
| \(6m\) | \((e(z),1,1,e(w))\) and \(P(z,w)=1\) |

At every other vertex the target flips parity exactly when the applicable check fails. Ordinary circuits for the target have size \(O(N^2+g_P+g_Q)\) on arity \(N\ge8m\). The checks copy \(P\) twice and \(Q\) once. Testing the three exact weights, the two ends of the open interval, and parity costs \(O(N^2)\) using the usual Boolean weight counter. The rail and constant tests cost \(O(N)\). For critical arity take the least \(N=6(2^t-1)-1\) at least \(8m\), which is \(O(m)\).

Comparable one-hot data words are equal. Consequently any legal path hitting both \(2m\) and \(4m\), or both \(4m\) and \(6m\), would exhibit both types of witness on the same \(z\). Disjointness forbids both paths. A path from the bottom to any weight at least \(4m\) would hit the first two checks. A path from any weight below \(4m\) to the top would hit the last two. Therefore

\[
d(X)=[|X|<4m]
\]

is one common endpoint separator, independent of the verifiers. In particular there is no complete legal path.

Define two fixed probe maps

\[
U(z)=(e(z),1,0,0),\qquad V(z)=(e(z),1,1,0),
\]

of weights \(3m\) and \(5m\). On a \(P\)-witness \(u\), there is a legal path from zero through \((e(z),e(u),0,0)\) to \(U(z)\), and a legal path from \(V(z)\) through \((e(z),1,1,e(u))\) to the top. On a \(Q\)-witness \(v\), there is a legal path from \(U(z)\) through \((e(z),1,e(v),0)\) to \(V(z)\). For every interval in these paths, add the coordinates of its upper endpoint in any order. The active check occurs at its specified endpoint, and the comparable one-hot data stay fixed between checks.

It follows that every coherent cut \(c\) gives a separator for the original pair via

\[
s(z)=c(U(z))\land\neg c(V(z)).
\]

The reduction uses two wired copies of \(c\), the dual-rail encoding and two output gates. Conversely, from any separator \(s\) of the verifier pair define

\[
c(X)=[|X|<2m]\ \lor\ \bigl([2m\le |X|<4m]\land s(\operatorname{decode}(D(X)))\bigr).
\]

At entry to the \(2m\)-layer, legality certifies a \(P\)-witness, so the cut stays true. Inside the band the data are unchanged on every edge. At exit into the \(4m\)-layer, legality certifies a \(Q\)-witness, so the lower endpoint could only have had cut value zero. Every other edge is within a constant region or within this band. This is a coherent cut with circuit size \(O(N^2+\operatorname{size}(s))\). Small coherent cuts on this subclass are thus equivalent to short separators of arbitrary circuit-described disjoint NP pairs, despite the common explicit endpoint separator. [Lean paths and fixed separator](ThreeCheckpointRepair.lean) · [Lean circuit-size transfers](ThreeCheckpointCircuits.lean)

## Oracle query bound for a common supplied separator

Fix \(N\ge6m\). Partition the first \(6m\) coordinates into three consecutive \(2m\)-coordinate blocks. Let \(U\) consist of the first block and \(V\) of the first two. In a default oracle all words are legal except those at weights \(m,3m,5m\). Reserve three words independently.

- \(L\) consists of any \(m\) coordinates in the first block.
- \(Z\) consists of \(U\) and any \(m\) coordinates in the second block.
- \(R\) consists of \(V\) and any \(m\) coordinates in the third block.

Each category contains exactly \(B=\binom{2m}{m}\) possibilities. In the first oracle, reopen \(L,R\) and keep its middle layer empty. In the second, reopen only \(Z\) and keep both outer layers empty. Both share the endpoint separator \([|X|<3m]\), and each has a coherent cut given by a weight threshold at any of its empty layers. Both targets have explicit polynomial-size circuits using only weight and equality tests beyond parity.

The first oracle has paths from the bottom to \(U\) through \(L\), and from \(V\) to the top through \(R\). The second has a path from \(U\) to \(V\) through \(Z\). Thus the first forces outputs \((1,0)\) at \((U,V)\), and the second forbids that pair.

Run a deterministic repair algorithm with the default oracle. If its evaluations at both probes use \(q<B\) total target queries, choose each reserved word outside their union. All queried values agree on both oracles, including all values of the supplied separator. The outputs of the algorithm at the probes agree on the two oracles, so one output cannot describe a coherent cut. The argument also applies to a synthesis algorithm making at most \(q\) total queries before returning a circuit.

For randomized repair, choose each reserved word uniformly in its category and then choose one of the two oracles with equal probability. For any fixed seed, its default transcript is fixed. Each query can hit at most one category, with probability at most \(1/B\). If \(q<B\), then with probability at least \(1-q/B\), neither world changes any of the queried values and at most one of their two outputs succeeds. The average success probability is at most \(1/2+q/(2B)\), hence worst-case success at least \(2/3\) requires \(q\ge B/3\). Also \(B\ge2^m\) by choosing one coordinate from each of \(m\) pairs. At critical arity \(N=6(2^t-1)-1\) take \(m=2^t-2\) for \(t\ge2\).

This is a query lower bound in a model where the target is available through evaluation. Reading a source gate list gives access to the reserved words in this particular construction. [Lean finite indistinguishability theorem](CoherenceRepairBarrier.lean)

## Conditional upper bound from ordinary interpolation

Suppose every pair of disjoint circuit-defined existential predicates has a separator with at most \(O(u^\gamma)\) ordinary gates, where \(u\) is the sum of the input arities and verifier gate counts and \(\gamma\ge1\) is fixed. The universal polynomial form of Mundici's H1 gives such a bound, with an adjusted exponent after encoding the two verifiers as formulas. The claim below for \(\gamma=1\) assumes a bound linear in this gate-count measure. [Schöning and Torán, §1](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06451/DagSemProc.06451.3/DagSemProc.06451.3.pdf)

Maintain two boundary layer predicates such that no legal path goes from an accepted lower state to a rejected upper state. At a middle layer, the two tests are existence of a legal prefix from an accepted lower state and existence of a legal suffix to a rejected upper state. They are disjoint by concatenation. Any separator gives the middle boundary and preserves the invariant on both halves. The boundary circuits can be included once in their respective verifier. Checking a named witness path has polynomial overhead in \(N+g\), where \(g\) is the size of the target circuit. [Finite boundary split in Lean](ParityBoundarySplit.lean)

Writing \(B_0=(N+g+2)^{O(1)}\), the maximum boundary size after \(j\) rounds is \(B_0^{O(\gamma^j)}\) for \(\gamma>1\), by the recurrence \(S_{j+1}\le C(B_0+S_j)^\gamma\). For \(\gamma=1\), the size at depth \(j\) is bounded by \(B_0C_1^j\) for a constant \(C_1\), so full bisection gives a polynomial-size coherent cut.

For \(\gamma>1\), stop after \(\lfloor\log_{2\gamma}N\rfloor\) rounds. On the interior layers of each remaining interval, take exact forward closure of its accepted lower boundary. Each interval spans \(h=O(N/2^j)\) layers. From an input word, enumerating its possible predecessor sequences up to length \(h\) costs \(N^{O(h)}\), since every backward step removes one coordinate.
Subproblems indexed by the deleted-coordinate subset can share
their results. A subset \(T\) of size less than \(h\) tests
parity at \(X\setminus T\) and disjoins the feasible extensions
by one present coordinate. A subset of size \(h\) tests the
left boundary at its induced word. This uses at most
\(\sum_{i\le h}\binom Ni\) subproblems per layer, each of size
\(O(N+g+S_j)\). The boundary invariant ensures this exact closure implies the upper boundary predicate at the last step. Combining the layer circuits gives size

\[
\exp\!\left(O\!\left(N^{\log\gamma/\log(2\gamma)}\log(N+g+2)\right)\right).
\]

This is subexponential in \(N\) on polynomial-size source families. The polynomial-budget implication from unrestricted H1 remains open in this argument.


With \(b=\log B_0\) and \(\alpha=\log\gamma/\log(2\gamma)\),
the simpler \(N^{O(h)}\) enumeration already gives the variable
source-size bound
\[
\log \operatorname{size}
=O_\gamma\!\left(
b+(N\log(N+2))^\alpha b^{1-\alpha}\right).
\]
Choose the depth near \(\log_{2\gamma}(N\log(N+2)/b)\), clamped
between zero and \(\lceil\log_2 N\rceil\). If the assumed linear
separator bound is instead linear in the bit length of the
verifier list, the indices introduce a factor \(\log(B_0+S_j)\)
per stage. In that case full bisection yields
\(\log \operatorname{size}=O(b+\log N\log(b+\log N))\).
The distinction matters for the linear exponent and leaves
the subexponential conclusion at any fixed exponent above one.

The subset dynamic program improves the bound further for
\(b\le N\). Set \(\rho=N/b\) and take depth near
\(\log_{2\gamma}(\rho\log(e\rho))\). The logarithm of the size
is bounded by
\[
O_\gamma\!\left(
b^{1-\alpha}\bigl(N\log(eN/b)\bigr)^\alpha+\log N
\right).
\]
Indeed the leaf term is \(O(h\log(eN/h))=O((N/2^j)(1+j))\).
Balancing it with \(\gamma^j b\) gives the stated depth.
A truth table caps the logarithm by \(O(N)\). In particular
H1 gives subexponential cut size whenever the source size is
subexponential in its arity.

## Polynomial repair for a known number of failed checkpoints

Consider a factorized checkpoint family where each legal edge
within the checkpoint band preserves a key \(z\), and passing
checkpoint \(i\) requires an accepting witness for \(P_i(z)\).
Suppose exactly \(r\ge1\) of the checks fail for every key,
with the same known count \(r\). The number of checkpoints
can grow with the arity.

A mask of size \(r\) together with one witness for each
unmasked check uniquely identifies the failed set. Every
failing check must be masked, and the cardinalities are
equal. Therefore the predicates saying that bit \(i\) of
this verified mask is one or zero are a disjoint verifier pair,
with polynomial-size verifiers if the number and total
size of the checks are polynomial. Under H1, obtain the mask
bits in parallel, choose a failed checkpoint, and use the cut
that accepts below its weight on key \(z\). An edge crossing
that threshold would pass the selected check with the same key.
Outside the band the cut is constant. This gives polynomial
repair for this family without composing separator sizes across
layers. [Finite mask and cut theorems](FrozenCheckpointCut.lean)
