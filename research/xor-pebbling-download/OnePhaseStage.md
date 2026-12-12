# One fresh phase per deterministic 2-CNF stage

Consider one stage of an arbitrary-width serial construction. Its raw formula is a 2-CNF on the input state \(s\), designated output state \(t\), a fresh pair \((a,b)\), and private variables. The input state ranges over a majority-closed domain \(S\), which may be given as an external promise on \(s\). The phase of the stage is \(p=a\oplus b\). Assume that for every \(s\in S\) and each \(p\) there is a lift, and that the next state \(t=u_p(s)\) is the same in all such lifts. The rail values and other private variables may have several possible assignments. The transition conclusions apply to the designated state outputs.

**Single-predecessor theorem.** Every output coordinate is a function of the fresh phase and at most one fixed input state coordinate. This predecessor coordinate is independent of the values of both the state and the phase.

## Reduce an output to its two phase values

Models of 2-CNF are closed under coordinatewise majority. Indeed, if the majority assignment falsifies a binary clause, each of its two literals is false in at least two of the three models. Their falsifying sets intersect, contradicting satisfaction. Projection and intersection with the input domain \(S\) preserve closure.

Take one deterministic output bit. On the extendible raw tuples \((s,a,b)\) it is a function preserving majority. This follows by choosing lifts for three tuples and taking their majority, because that raw majority determines its own phase and therefore its unique output. A Boolean majority-preserving function on a majority-closed Boolean domain is constant or a signed coordinate copy. [MedianCopy.lean](MedianCopy.lean)

If this output copies a state coordinate, its predecessor is already fixed. Otherwise rename the two rails, and complement both if needed, so the output copies \(a\). These changes preserve \(p=a\oplus b\). Let \(f_0(s)\) and \(f_1(s)\) be the output under phase zero and phase one. Fixing either phase adds a binary equality or inequality, still giving a majority-closed relation. Thus each \(f_i\) is constant or a signed copy of one state coordinate by the same majority argument on \(s\).

The signature of a state is \((f_0(s),f_1(s))\). The image of the raw lift relation onto the signature and the two rails remains majority-closed because the two signature coordinates preserve majority.

## Four signatures restrict predecessor changes

At signature \((v,v)\), the rail relation consists of all pairs with \(a=v\). At \((v,\neg v)\), it consists of all pairs with \(b=v\). These are exact. For each state and each phase there is a lift, its \(a\) is prescribed, and its \(b\) is then determined by the phase.

The two equal signatures \(00,11\) cannot coexist with an unequal signature \((v,\neg v)\). In lifts for \(00,11\), set \(b=\neg v\), which is allowed because those signatures fix only \(a\). Take their majority with any lift of \((v,\neg v)\). The majority signature is \((v,\neg v)\), but its rail \(b\) equals \(\neg v\), which is forbidden. The two unequal signatures \(01,10\) likewise cannot coexist with an equal signature \((v,v)\). In the unequal lifts choose their free rail \(a\) equal to \(\neg v\) and use the analogous majority contradiction.

If every signature is equal, then \(f_1=f_0\). If every signature is unequal, then \(f_1=\neg f_0\). When both kinds occur there is at most one of each, and these two signatures agree on one coordinate. Thus one phase branch is constant and the other is a signed copy of a single input state coordinate or constant. This proves the theorem. [Lean signature classification](OnePhaseStage.lean)

## Consequences for long serial constructions

Let each stage have its own independent phase \(p_j\), with a fixed initial state. State widths may vary. Each terminal output can be traced backwards along one predetermined path of input state coordinates. The bit on that path obeys
\[
z_j=\alpha_j(p_j)z_{j-1}+\beta_j(p_j)
\]
over \(\mathbb F_2\), where \(\alpha_j,\beta_j\) are affine functions of one bit. The path may terminate early at an update independent of the predecessor. The argument applies to earlier outputs as well as terminal outputs.

For \(k\ge1\), each output has a degree-\(k\) approximation of uniform error at most \(2^{-(k+1)}\). Consider the suffix after the last identically zero multiplier. If it has fewer than \(k\) nonconstant multipliers, the expansion already has degree at most \(k\). The state at the reset is affine in the reset phase, or constant if there is no reset. Otherwise cut just before the last \(k\) nonconstant multipliers. Replace the state entering that suffix by its more likely value. The resulting expansion has degree at most \(k\): even the first additive term multiplies at most \(k-1\) later nonconstant factors. Error requires the entering state to differ from the replacement and all \(k\) later nonconstant multipliers to equal one. Independence of the fresh phase bits bounds this probability by \(2^{-1}2^{-k}\), as in the [one-bit recurrence](LowDegreeSelectors.md#a-limit-of-one-bit-updates).

For \(q\) state outputs, approximate each along its own path and take the union bound. Degree \(O(\log(q/\epsilon))\) suffices for simultaneous agreement on at least a \(1-\epsilon\) fraction of the inputs, regardless of the stage count or the state widths. This concerns the specified deterministic state outputs. The bound also gives a lift when all raw outputs of the serial construction satisfy the same deterministic-stage hypothesis.

## Reversible stages with any number of independent phases

Suppose both transitions \(u_0,u_1\) are permutations of the same state set \(S\). Any nonconstant output on \(S\) is nonconstant in both phase branches by surjectivity. The constant-branch alternative is therefore excluded. Every output is consequently constant, a signed input copy, or a signed input copy plus the fresh phase. All state outputs of a composition of reversible stages are affine in the initial state bits and phase bits.

On the state quotient by fixed coordinates and signed equalities, the phase-zero transition permutes the remaining coordinates up to signs. Distinct output coordinate classes must have distinct input classes, since otherwise their signs would agree throughout the surjective image. At most one quotient coordinate can change when the phase is flipped in one stage. All changing raw outputs are signed copies of one of the two rails in the raw relation. Their phase-zero values are signed copies of the same rail value because \(a=b\). Surjectivity of \(u_0\) puts them all in one signed class of \(S\).

There is an exact extension to a single reversible stage with any number \(m\) of independent fresh phases. In this setting use \(m\) disjoint fresh pairs in the one raw formula, and assume a unique next state \(u_p(s)\) for every \(s\in S\) and \(p\in\mathbb F_2^m\), with every \(u_p\) a permutation of \(S\). On the state quotient, the realizable stages are exactly
\[
u_p(s)=P(s)+Mp,
\]
where \(P\) is a signed coordinate permutation of \(S\), each column of \(M\) is zero or a coordinate unit, and \(S\) is invariant under every coordinate flip used as a column. Fixed coordinates are restored as their constant values.

For necessity, fix every phase except one. The other phase restrictions are each a raw equality or inequality. Projection still gives a one-fresh-phase stage. The reversible single-phase conclusion shows that the predecessor coordinate of any nonconstant output stays the same across this edge of the phase cube. Connectivity of the phase cube makes the predecessor globally constant. In quotient coordinates the stage has the form \(u_p(s)_j=s_{\pi(j)}+c_j(p)\), where \(\pi\) does not depend on \(p\). Each edge can change at most one coordinate of \(c(p)\).

To see why \(c_j\) is affine, suppose a two-coordinate restriction has nonzero second derivative. Fix all other phases. Retain just its predecessor state bit \(z=s_{\pi(j)}\), the four rails of these two varying pairs, and the chosen output bit. The projected relation is majority-closed and both values of \(z\) occur at every pair of phases. The output \(z+c_j(p)\) is functionally determined by \(z\) and the four rails. The signed-copy lemma makes it a signed copy of a rail, since copying \(z\) or taking a constant would contradict the choice of face. Rename the pairs and the two rails within a pair so that the output belongs to rail \(a\) of the first pair \((a,b)\).

A nonlinear Boolean function on two bits has odd support size. Complementing both rails of the output pair if needed toggles the sign of the output and preserves that pair's phase. Complementing selected mates translates the phase coordinates without changing the output rail. These complement operations preserve majority and normalize the restriction to
\[
a=z+(p_1p_2).
\]
Now use the required lifts at \((z,p_1,p_2)=(0,1,0),(0,1,1),(1,0,0)\). Their projections onto \((z,a,b)\) are \((0,0,1),(0,1,0),(1,1,1)\), respectively. Majority gives \((0,1,1)\), which has \(p_1=0\) and violates \(a=z+(p_1p_2)\) whatever the second pair does. [Lean three-lift contradiction](OnePhaseStage.lean)

Every two-coordinate second derivative is therefore zero, which implies the phase offset vector \(c\) is affine. Put its constant part in \(P=u_0\). Since each cube edge affects at most one signed coordinate class, the linear part \(M\) has the required column property. Surjectivity on each such edge implies invariance of \(S\) under the corresponding flip.

The fixed predecessor and affine offset proofs for one designated output only use that this output takes both values as the input state varies, at every phase. Thus that scalar conclusion also applies to stages without reversibility when this nonconstancy condition holds for the designated output.

For sufficiency, assign each phase with a nonzero column to the single output wire it toggles. On that wire, join the phase pairs in series by raw equalities, with the signed source from \(P\) at the first end and the output coordinate at the last end. At each fresh pair its XOR phase is added to the wire value. Distinct physical pairs can use separate raw endpoint variables, since adjacent ones are equated by ordinary binary clauses. Unused phases have unconstrained pairs. Restore signed copies and fixed output values by equalities and units. Each column flip preserves \(S\), so every phase gives a reversible map on \(S\).

In particular idle and a nontrivial order-three permutation cannot be two choices of a reversible stage within this model. Composing any number of reversible stages preserves affinity even when independent phases are batched. The general single-predecessor theorem and its approximation corollary allow nonreversible steps under the single-phase hypothesis.

The finite rail classification, its predecessor conclusion with signed-copy hypotheses, and the two-pair contradiction are checked in Lean. The raw projection, approximation and reversible representation are proved above.
