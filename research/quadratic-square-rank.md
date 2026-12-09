# Exact rank is #P-complete from the second power of an ordered quadratic map

An ordered map is a nondecreasing endomap of the full numerical binary chain \([0,2^s-1]\). Each output bit is specified by an explicit multilinear polynomial of degree at most two over \(\mathbb F_2\). The description size includes the \(s\) state bits and the list of output monomials. The physical width is \(2^s\).

For every fixed \(L\ge2\), computing \(|\operatorname{im}(f^L)|\) is \(\#\mathsf P\)-complete under polynomial-time metric reductions. Deciding \(|\operatorname{im}(f^L)|\ge K\), with \(K\) in binary, is \(\mathsf{PP}\)-complete under polynomial-time many-one reductions. Both classifications hold when \(L\) is given in binary. The case \(L=2\) needs only two identical letters, so the joint degree in state and clock is already two. The hard instances can use integer polynomials that are Boolean on the cube and therefore represent the same map over every field.

## Two passes convert quadratic equations into image multiplicity

Let \(P:\{0,1\}^n\to\{0,1\}^k\) have quadratic coordinates, with \(k\ge1\). Partition the state into a high \(n\)-bit block \(a\) and three \(k\)-bit blocks \(z,u,v\). Use ordinary numerical order with \(a\) most significant. Write \(b(z)\) for the most significant bit of \(z\) and \(b(z)P(a)\) for coordinatewise multiplication by that bit. Define
\[
 f(a,z,u,v)=(a,P(a),z,b(u)z).
\]

All output bits have degree at most two. The leading block preserves the order between different \(a\)'s. For a fixed \(a\), the copied \(z\) block preserves the order between different \(z\)'s. With \(a,z\) fixed, the output's only dependence on the remaining input is via \(b(u)\). Its increase from zero to one changes the final output block from zero to \(z\). This proves monotonicity on the entire chain.

A second pass gives
\[
 f^2(a,z,u,v)=(a,P(a),P(a),b(z)P(a)).
\]
For each \(a\), both bit values of \(b(z)\) occur among initial states. The two possible outputs agree exactly when \(P(a)=0\). Different \(a\)'s give different high output blocks, so
\[
 |\operatorname{im}(f^2)|=2^{n+1}-|\{a:P(a)=0\}|.
\]
One pass gives one output per \(a\) at \(z=0\) and two per \(a,z\) at every nonzero \(z\). Its rank is \(2^n(2^{k+1}-1)\), independent of \(P\). A third pass gives one output per \(a\), since its selector is then \(b(P(a))\). Every third-pass output is fixed.

## Any fixed power from two onward

For the prescribed exponent \(L=r+1\ge2\), replace \(u\) by \(r\) consecutive \(k\)-bit registers and set
\[
 f(a,z,u_1,\ldots,u_r,v)=(a,P(a),z,u_1,\ldots,u_{r-1},b(u_r)z).
\]
All the copied registers precede the controlled output. The same lexicographic comparison proves monotonicity. At pass \(r+1\) the leading \(z\) block and all \(r\) copied registers equal \(P(a)\). The final selector comes from \(u_r\) at pass \(r\), which contains the original \(z\). The rank formula is therefore unchanged. For fixed \(L\), the \(n+(L+1)k\) physical bits and the monomial description have polynomial size. At pass \(L+1\) the selector also becomes a function of \(a\).

## Hardness and matching upper bounds

For a Boolean verifier \(C\) with \(m\) primary input bits, put those bits and one variable for each gate output in \(a\). For a gate with output \(w\) and arguments \(x,y\), use the test \(w+xy\) for AND, \(w+x+y+xy\) for OR, and \(w+1+x\) for NOT. Add one test requiring the verifier's output bit to be one. For every input, its actual trace is the only assignment satisfying all gate equations. Thus the zero count of \(P\) is the number of satisfying inputs of \(C\). This counting reduction is the usual unique-trace encoding into quadratic systems. [Quadratic encoding, Section 8](https://arxiv.org/abs/2609.07769)

The metric reduction constructs the map and subtracts its returned rank from \(2^{n+1}\). For threshold hardness in the stated direction, require output zero in the last equation. Now
\[
 |\operatorname{im}(f^L)|=2^{n+1}-2^m+|\{x:C(x)=1\}|.
\]
For strict majority and \(m\ge1\), choose \(K=2^{n+1}-2^m+2^{m-1}+1\). Then rank at least \(K\) is equivalent to strict majority of the verifier's input assignments.

For membership, an ordered product \(g\) on a nonempty chain has one newly attained value at input zero and one at every input \(x>0\) such that \(g(x-1)<g(x)\). Guess one \(s\)-bit state \(x\), and accept exactly at those states. For each fixed \(L\), evaluation of \(g=f^L\) takes polynomial time. The argument also applies to a binary exponent \(L\). Evaluate each trajectory for at most \(\min(L,2s(s+1))\) steps, using the quadratic iteration bound. This gives a \(\#\mathsf P\) machine with exactly \(|\operatorname{im}(f^L)|\) accepting paths. [Quadratic iteration bound](quadratic-state-iteration.md)

For \(1\le K\le 2^s\), a \(\mathsf{PP}\) machine uses one extra initial choice. On the first branch run the rank-counting machine. On the second branch accept on exactly \(2^s-K+1\) of its \(2^s\) paths. Strictly more than \(2^s\) of all \(2^{s+1}\) paths accept exactly when rank is at least \(K\). Thresholds outside that range are decided directly.

At degree one, \(f(x)=Ax+c\) over \(\mathbb F_2\) and the image rank of \(f^L\) is \(2^{\operatorname{rank}_{\mathbb F_2}(A^L)}\). Binary matrix powering and Gaussian elimination take polynomial time even for binary \(L\). At one application the quadratic case is also polynomial-time. In a fixed carry class, the difference between the values of an output bit at adjacent inputs is affine in their shared high prefix. Gaussian elimination counts simultaneous zeros of these differences. The square is therefore the first hard power at the first hard degree. [Single-letter image count](quadratic-carry-rank-select.md)

For a safe graph repeating one quadratic letter, any suffix-safe label still takes deterministic polynomial time by the same stabilization bound. Exact image counting and evaluating a queried trajectory have different complexity on this family.

In particular the single-letter algorithm for counting image values in an order interval cannot extend unconditionally to arbitrary products of the same degree. Asking for the count in the whole chain after two identical letters already gives the hardness above. A method that needs exact rank at that point therefore asks for more than the suffix-safe query itself.

## The same hard maps over every field

The checks can be chosen to take values in \(\{0,1\}\) over the integers on every Boolean input. For \(w=xy\), take
\[
 w(1-x),\qquad w(1-y),\qquad w+xy-wx-wy.
\]
The first two reject incorrect outputs on mixed inputs. For \(x=y=0\), the last check equals \(w\). For \(x=y=1\), it equals \(1-w\). For mixed inputs it equals zero. The three simultaneous zeros therefore encode exactly the correct gate outputs. Apply the same list to the complemented inputs and output for an OR gate. The polynomial \(1-x-w+2xw\) rejects exactly the incorrect outputs of a NOT gate. The output check uses \(1-w\) or \(w\) as before. These equations retain the unique-trace property. The ordered register map uses only unchanged bits and ordinary products in addition to the checks. Thus its integer coefficients describe the same Boolean ordered map in all characteristics. The upper bounds also apply over any fixed field model with polynomial-time evaluation of the Boolean decoder.

The finite ordered map, its square image and the exact cardinality identity are checked in Lean. The gate-trace reduction and complexity bounds are written proofs. [Lean](OrderedSquareRank.lean) · [Axiom audit](ordered-square-rank-audit.log) · [Finite replay](check-square-rank.py) · [Replay output](quadratic-square-rank-replay.log)
