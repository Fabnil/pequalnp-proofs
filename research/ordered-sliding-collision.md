# Two consecutive quadratic ordered letters make local collision search NP-complete

Let \(t\) be a \(k\)-bit binary clock and \(x\) an \(s\)-bit numerical state. Each letter \(F_t(x)\) is a total nondecreasing map on the full chain of \(2^s\) states. Each output bit is given by a joint multilinear polynomial of degree at most two over \(\mathbb F_2\). Given two distinct states and a binary interval of possible starting clocks, ask whether their images agree after applying \(L\) consecutive letters from some start in the interval. Require the whole window to be defined.

- For \(L=1\), both existence and exact counting of starts take polynomial time at arbitrary physical width.
- For \(L=2\), existence is \(\mathsf{NP}\)-complete and counting is \(\#\mathsf P\)-complete under parsimonious reductions. The physical width of the hard instances may be exponential.
- For any fixed \(L\), both problems take polynomial time at polynomial physical width. The general running time is \(2^{O(sL)}\operatorname{poly}(k,L,\text{decoder size})\).

The same source pair is reinitialized at each potential start. This is a local window problem. It does not supply a witness clock to an algorithm evaluating either a full product or one forced cut label.

## First and second letters

For fixed \(x,y\), the vector \(F_t(x)+F_t(y)\) is affine in \(t\), as its pure clock-quadratic terms cancel. Decompose the given interval into \(O(k+1)\) disjoint aligned binary blocks, each with a fixed high prefix. Gaussian elimination counts the equality solutions in each block.

To prove hardness, let \(P(t)\in\{0,1\}^d\) list quadratic verifier residuals, where \(d\ge1\). The low clock bits enumerate a candidate witness and its proposed gate values. The residual of an AND gate, for instance, is the proposed output plus the product of the two inputs. Include the acceptance equation. Every witness has a unique correct trace, so the zeros of the residual vector correspond bijectively to accepted witnesses. Add an ignored high clock bit and allow every start where that bit is zero, including the last address before the high bit changes.

Write the state as three \(d\)-bit fields \((z,u,v)\), in decreasing significance, and let \(b(u)\) be the high bit of \(u\). Define
\[
F_t(z,u,v)=(P(t),z,b(u)z).
\]
The last term is the bitwise product of the scalar \(b(u)\) with the word \(z\). The first field is constant in the state. The next one preserves order across \(z\)-blocks. Within any such block, the last field goes from zero to \(z\) when \(b(u)\) increases. Thus the map is numerically nondecreasing on the full chain. Every coordinate has joint degree at most two.

Two letters give
\[
F_{t+1}(F_t(z,u,v))=(P(t+1),P(t),b(z)P(t)).
\]
Use the fixed sources \((0,0,0)\) and \((2^{d-1},0,0)\). Their images agree exactly at \(P(t)=0\), independently of \(P(t+1)\). The circuit transformation is polynomial and it preserves counts. For membership, guess exactly one starting clock and evaluate its two letters on the two sources.

An instance can instead occupy the high clock prefix, with the witness and trace in the low suffix. A single decoder for each input length then works for all instances via one starting interval per instance. Crossing from the last clock of one block to the next block has no effect on the collision test.

## Fixed windows at bounded physical width

Write \(B=2^{\lceil\log_2 L\rceil}\) and \(t=hB+r\). Fix the low word \(r\) by enumerating at most \(2L\) cases. For every \(0\le j<L\), the address \(t+j\) has a constant low word and its high word is either \(h\) or \(h+1\). Partition the high word by the first zero bit from the low end, including the all-ones case. In each piece, binary increment of the high word is affine over \(\mathbb F_2\): a fixed suffix changes and the remaining bits are copied. The window interval excludes overflow. Intersect with a disjoint aligned cover of that interval. The resulting \(O(L(k+1)^2)\) pieces are disjoint subcubes on which all needed clock shifts are affine. When \(L>2^k\), there are no valid starts.

Enumerate both hypothetical state paths, starting at the two prescribed states and ending at the same state. There are at most \(2^{2sL}\) choices. For each path pair and each clock piece, the transition conditions are at most \(2sL\) quadratic equations in the free clock bits. Each start has exactly one pair of actual paths, so adding the counts over all pieces and path pairs counts each collision start once.

For a system of \(m\) quadratic equations \(q_i(u)=0\), expand the indicator of simultaneous vanishing and sum:
\[
\#Z=2^{-m}\sum_{\lambda\in\mathbb F_2^m}
  \sum_{u}(-1)^{\sum_i\lambda_i q_i(u)}.
\]
Every inner sum is computable in polynomial time. For a mixed term \(xy\) with coefficient one, write the quadratic as \(xy+xA(z)+yB(z)+C(z)\), with \(A,B\) affine in the other bits. Summing over \(x,y\) leaves \(2(-1)^{C(z)+A(z)B(z)}\). Repeatedly eliminate mixed pairs. For an affine exponent the sum is zero if any linear term remains, and otherwise is a signed power of two. The integers have polynomially many bits. This takes \(2^m\operatorname{poly}(k,L,\text{decoder size})\) operations, giving the stated bound.

Lean checks order preservation on the full lexicographic three-field state, the exact two-letter collision identity for independent parameters \(P(t),P(t+1)\), and the two-variable quadratic elimination identity. The reductions and the window algorithm are written proofs. [Lean](OrderedTwoStepCollision.lean) · [Axiom audit](ordered-two-step-collision-audit.log) · [Related square rank result](quadratic-square-rank.md)
