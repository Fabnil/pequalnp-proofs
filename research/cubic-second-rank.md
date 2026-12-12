# Cubic rank testing at the second and third quantifier levels

Distinguishing full product rank one from two is \(\Sigma_2^{\mathsf P}\)-hard on sixteen numerically ordered states with joint state-and-clock degree at most three. A family of such words with invariant parameter prefixes also realizes exact witness counts for second-level predicates. On that family, asking whether the rank is below a specified power of two is \(\Sigma_3^{\mathsf P}\)-complete.

## One duplicated candidate gives the complete raw rank

Use the [second-level cubic decoder](./cubic-second-level.md) with \(Z=s=0\), so only its setting pass is used. For the formula \(\exists Y\,\forall Z\,V(u,Y,Z)\), the inner scan at \(Y\) searches for a bad \(Z\) and its verifying gate trace. Its output occupies the lower three state bits. The upper bit is \(G\). Each following latch normalizes the lower bits to state 3 and ORs \(G\) with the reported value of the check for no bad \(Z\).

A rejected outer candidate has a bad \(Z\). The reflected eight-state inner product then sends **every** lower starting state to 1. Its latch keeps \(G\) and normalizes the lower state to 3. An accepted outer candidate might start in an unprepared lower state, so duplicate each candidate by adding an unused clock bit just below the \(Y\) field and above the whole inner scan and latch. The first copy always normalizes the lower state. If the candidate is accepted, its second copy starts at lower state 3 and the inner product sends 3 to 7. The second latch then sets \(G=1\), independently of the first copy's output. Later candidates preserve that value.

If no \(Y\) passes, the original high bit survives from every raw starting state and the complete image is \(\{3,11\}\). If some \(Y\) passes, the image is precisely \(\{11\}\). The duplication uses the same cubic formulas. The binary horizon is the full scan with one additional clock coordinate, so no selector for the extra copy is needed. This proves the promised rank-one-versus-two lower bound from quantified truth. With the verifier matrix as the description of a member of the displayed family, rank one is exactly the formula \(\exists Y\,\forall Z\,V\), which also gives the \(\Sigma_2^{\mathsf P}\) upper bound for that representation. [Lean pass and rank](./CubicSecondRank.lean) · [Axiom audit](./cubic-second-rank-audit.log)

## Rank counts second-level witnesses

Let \(D(u,X)\) be any \(\Sigma_2^{\mathsf P}\) predicate with \(a\) external parameter bits \(X\). Use its uniform polynomial-time verifier matrix \(V(u,X,Y,Z)\) in the block above. Put all \(X\) bits in an invariant highest state prefix. For a fixed \(X\), the suffix runs the sixteen-state word with the same clock, the same verifier architecture and the same work size. Its trace equations are quadratic in the guessed bits, \(Y,Z\), and \(X\). Multiplying them by the linear challenge taps yields degree at most three in state and clock together. This expression enters only the fresh lowest bit. The upper formulas of the sixteen-state word have their original joint degrees, and the unchanged prefix keeps the order between blocks.

The full product rank is
\[
  2^{a+1}-|\{X\in\{0,1\}^a:D(u,X)\}|.
\]
The images for distinct \(X\) have distinct highest prefixes, so the ranks add. This uses the [rank sum for invariant prefixes](./LaneRankSum.lean). The decoder description and binary horizon length are polynomial in \(|u|\) and in the allowed length \(a\). The physical width is \(16\cdot 2^a\).

A rank below \(2^{a+1}\) is equivalent to existence of an \(X\) with \(D(u,X)\). Taking \(D=\exists Y\,\forall Z\,V\) gives \(\Sigma_3^{\mathsf P}\)-hardness at joint degree three for this rank threshold. The explicit matrix \(V\) gives a matching upper bound for the verifier-indexed family. More generally, subtracting exact rank from \(2^{a+1}\) counts arbitrary polynomial-length witnesses to a \(\Sigma_2^{\mathsf P}\) predicate. Upper bounds from the decoder alone, including at polynomial physical width, remain separate problems.

Lean checks the unconditional normalization by the first copy, the block rule after duplication, and the full finite image rank. The gate-trace parameterization and the complexity transfers are written proofs. To run the Lean file, compile its two existing dependencies, PureCubicEight and CubicSecondLevel, into a directory on the Lean search path.
