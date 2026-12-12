# Coherent-cut size and inversion under unique witnesses

Let \(V(x,y)\) be a fixed verifier on \(n\) input bits and \(q\ge1\) witness bits, with at most one accepting witness \(y^*(x)\) for each \(x\). Write
\[
b(x)=[\exists y\ V(x,y)],\qquad I(x,j)=[b(x)=1,\ j\le \operatorname{ord}(y^*(x))].
\]
The definition of \(I\) is zero when \(b=0\). Compare strings in binary lexicographic order, most significant bit first. All circuit sizes below count fan-in-two Boolean gates and permit wire duplication and a shared pair of constants.

There is one safe graph per length on four ordered states, with a singleton start, singleton forbidden finish, saturated unit up and down \(U,D\), and identity. Every product has rank exactly three. If \(g\) is the least coherent-cut circuit size and \(s\) the minimum size of a circuit computing \(I\), then
\[
s-2\le g\le
\begin{cases}
s+O(1),& b(x)=1\ \text{for every }x,\\
2s+O(1),& \text{otherwise}.
\end{cases}
\]
The graph decoder uses one copy of \(V\) and \(O(1)\) logic gates outside address wiring. A size comparison with \(O(n+q)\) additional gates also holds for total unique relations using only \(U,D\) on five states with defect three. In particular cut size can be equivalent to inverse-comparison size even when the designated decision probes all yield the same bit.

## Four states and the entire comparison function

Use states \(0,1,2,3\), start at 1, and forbid 3 at the terminal layer. Put \(M=2^q\). For each \(x\) in lexicographic order make a block of length \(2M\). The first half enumerates \(y\) with letter \(U\) at an accepting witness and identity otherwise. The second half enumerates \(y\) with \(D\) at an accepting witness and identity otherwise. Finish with \(U\). Each whole block acts as identity or \(D\circ U=\min(\,\cdot\,,2)\); both fix 1 and 2. The final product is exactly \(U\), because \(U\circ\min(\,\cdot\,,2)=U\). The actual start at 1 ends safely at 2.

Probe state 2 at the boundary \(j\) in the second half of input block \(x\), before its \(j\)-th suffix slot. If \(b(x)=1\) and \(j\le y^*(x)\), the actual start is at 2 at this boundary: it has been raised once and has not yet been lowered. Otherwise there is no remaining lowering in the current block. The probe remains at 2 until the last letter and then reaches 3. Thus the probe is forced to \(I(x,j)\) for every simultaneously supplied pair \(x,j\). The time code is the literal concatenation \(0\,\Vert\,x\,\Vert\,1\,\Vert\,j\) with all state bits fixed. This yields the lower size bound by input substitution.

Lean checks that the last up shift absorbs any list of completed blocks on all four states, and that the unique possible drop forces the comparison even if no monotonicity of the proposed labels is assumed. [Finite proof](UniqueWitnessCutComparison.lean) · [Axiom audit](unique-witness-cut-comparison-audit.log)

For the upper bound take the downset of the actual singleton trajectory. At time \(L\,\Vert\,x\,\Vert\,p\,\Vert\,j\) in the blocks the path is at \(1+[b(x)\land(p=I(x,j))]\). Also \(b(x)=I(x,0)\). At the first tail layer the low scheduling bits are all zero, so \(p=0\), \(j=0\), and the expression in brackets is false. At the terminal layer \(L\land j_{\mathrm{low}}\) holds, and the path is at \(2\). Taking the disjunction of this tail flag with the expression in brackets encodes the singleton's height above \(1\) on every valid address. The state test takes a constant number of further gates and invalid addresses can have arbitrary labels. This proves the constant additive overhead.

Given a witness circuit which outputs existence \(b\) and all \(q\) witness bits when \(b=1\), the comparison requires only \(O(q)\) further gates. Conversely a cut circuit \(C\) gives existence with one suffix query at \(j=0\) and gives a witness with \(q\) further queries. At each binary search step the next bit is the answer to the threshold whose address is the already decoded prefix followed by 1 and then zeros. Each instance of \(C\) uses the same input block \(x\); all other address ports are previous reply wires or constants. Correctness is needed only when \(b=1\). In the total case there is no existence query. This gives an extraction bound of \((q+1)g+2\) gates or \(qg+2\) for total relations, with unrestricted depth.

## The same additive transfer without identity

For a total unique relation reuse the five-state two-shift word of [the rank-two replay](ordered-shift-five-states.md) without its initial prelude. On \(0,\ldots,4\) start at 2 and forbid 4. In a block of length \(4M\), scan \(j\) first with pair \(DD\) at the unique witness and pair \(UD\) elsewhere. The second half reverses all first-half signs and their order. Finish with \(U\). Running signed height is between \(-2\) and \(1\) globally and ends at \(1\); since every block has a witness, the range has size three. By the [shift envelope](ordered-shift-rank-defect.md), the rank is exactly two. Alternatively the trajectories of 2 and 3 move by the signed height without saturation and end at 3 and 4, respectively. The true trajectory is safe.

At the even first-half boundary \(2j\), the trajectory of 2 is at state 2 if \(j\le y^*(x)\). Otherwise the trajectory of 3 is at state 1, so monotonicity forces the probe at state 2 into the forbidden future as well. Hence the forced label is \(I(x,j)\) on \(0\,\Vert\,x\,\Vert\,0\,\Vert\,j\,\Vert\,0\), another literal projection. At first-half time \(2j+\delta\) with \(0\le2j+\delta<2M\), the actual state is
\[
\delta+2 I(x,j+\delta).
\]
Use \(I(x,M)=0\) at the end and reflect the local time in the second half. The actual trajectory is reversed there because every inverse unit action is valid along the original trajectory. Reflection and the one-bit increment for \(j+\delta\) take linear size. Thus a singleton reachable cut again uses one comparator circuit and \(O(n+q)\) other gates. At a block midpoint the probe at state 2 always rejects. Decoder access takes one copy of \(V\); reflect the low time field to locate a second-half guard, and flip the first-half sign.

## Consequences and limits

[Parallel witness probes](parallel-witness-probes.md) give nonadaptive inversion and general unique-search reductions. [Shallow decoders](shallow-defect-one-cuts.md) apply this clock to restricted-basis lower bounds even with constant midpoint labels.

Earlier constructions obtain witness extraction by bisection on [ordered maps that may expand adjacent gaps](two-update-boundary.md) and [stationary partial functions](global-schaefer-time.md#transferring-sat-search). The quantitative equivalence here uses a fixed four-state or five-state nonexpansive alphabet, constant absolute defect, and direct projections of the entire inverse comparison.

## A single-scan limit with independent candidate flags

The unambiguity assumption matters for this particular layout. Suppose a prefix scans \(M\) independent bits, doing nothing on zero at slot \(i\) and applying a fixed nondecreasing nonexpansive map \(R_i\) on one. The rest of each complete block can depend arbitrarily on the same bits, but must fix both anchors \(L,L+K\), \(K\ge1\), on every bit pattern. Suppose also that every singleton hit raises the lower anchor at the prefix boundary to at least \(L+K\). Then the worst-case absolute defect of the complete word is at least \(MK\).

No clock prefix can reduce the distance between the two anchors, since the remainder cannot restore a lost distance. Thus every \(R_i\) preserves the width \(K\) on each reachable anchor interval just before slot \(i\), when the slot is enabled. At prefix \(j\), use the \(j+1\) histories consisting of zero bits followed by \(i\) ones, \(0\le i\le j\). Their lower endpoints are increasing with separation at least \(K\). At the next slot the all-zero history contributes the endpoint \(L\). Applying \(R_{j+1}\) to the previous \(j+1\) histories gives endpoints starting at \(R_{j+1}(L)\ge L+K\) by the singleton condition. For any successive old endpoints \(u<v\) with \(u+K\le v\), monotonicity and preservation on the interval \([u,u+K]\) give
\[
 R_{j+1}(v)\ge R_{j+1}(u+K)=R_{j+1}(u)+K.
\]
This proves the induction. The all-one prefix therefore displaces \(L\) by at least \(MK\). For a nondecreasing nonexpansive map \(P\) on \(0,\ldots,N\), displacement is between \(P(N)-N\) and \(P(0)\), each bounded in absolute value by the defect \((N-P(N))+P(0)\). Prefix defect cannot exceed full defect. The result concerns one pass with inactive identity and preserved anchors. Repeated scans of the same bits need a separate argument.
