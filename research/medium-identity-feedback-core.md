# Polynomial evaluation of identity feedback cores on complete runs longer than the queue

Consider a closed ordered quadratic core with identity quotient. Fix its invariant higher prefix \(u\), and write its remaining \(w=j+2\) raw bits as \(q=(b,v,a)\), where \(v\) has \(j\) bits and \(j\ge2\). The accepted activity sign \(B(t)\) is affine in the clock. On an active input \(b=B(t)\), shift the queue left and append its possibly state-dependent feedback bit \(F_t(u,q)\). On an inactive input, the first \(w-1\) bits are reset to \(1-B(t)\), and the last bit is again the prescribed quadratic feedback. The whole map is ordered and joint quadratic.

Assume every complete run of \(B\) has length at least \(w+1\). In particular, for nonconstant affine \(B\) this holds if the weight \(M\) of its least supported address bit is greater than \(w\). The closed core has a uniform polynomial-time endpoint evaluator, at exponential state width and horizon. This extends the long-block identity result to all such \(M\), with arbitrary permitted feedback. It does not evaluate lower triangular rows. [Closed active cores](closed-active-core-compilers.md)

## A one-bit code across runs

On an inactive input at fixed \(u,b,t\), all but the last output bit are constant as a function of \(v,a\). The last bit is therefore an ordered quadratic Boolean function on those raw bits. The rectangular influence bound says it reads only the highest two bits of \((v,a)\), which belong to \(v\) since \(j\ge2\). In particular it ignores the old \(a\). If a run has constant sign \(b_0\), inactivity persists in the run. After two consecutive inactive steps the state is canonical: the first \(w-1\) queue bits are \(1-b_0\), and the last bit is the known feedback on that uniform inactive prefix at the last address.

At a full run start it suffices to remember whether the incoming queue is exactly the uniform word \(b_0^w\). A nonuniform word fails the activity test within its first \(w\) steps: some initially supplied bit differs from \(b_0\) and eventually reaches the head, regardless of feedback. With at least \(w+1\) run steps, this leaves at least two inactive steps. Hence all nonuniform inputs end in the same canonical inactive state \(I\). A uniform input has one determinate output \(U\), computable from its prescribed initial word.

The next complete run has the opposite sign. To compute the next one-bit code, it remains to test whether each of \(I\) and \(U\) is the uniform word with that opposite sign. For \(I\), test its last bit. For \(U\), the following clock-only predicates suffice.

## Test the uniform start

Number the steps of the current run from \(0\) to \(R-1\), where \(R\) is its length. Let \(D(t)\) be the feedback on the uniform queue \(b_0^w\) plus \(b_0\), so a nonzero value emits the opposite bit. The first nonzero \(D\), if any, is the first emitted wrong bit. Starting from uniform, a wrong bit emitted at step \(d\) first causes inactivity at step \(d+w\).

- If some nonzero \(D\) occurs by step \(R-w-2\), there are at least two inactive steps at the end. The answer for \(U\) equals that for \(I\).
- If the first nonzero value is at \(R-w-1\), there is exactly one inactive step, at the last address. Its first \(w-1\) outputs are already the opposite bits. Its last value depends on the first two \(v\) bits of that failed input, which are the two feedback bits emitted just after the first discrepancy. Evaluate those two feedback steps from the known uniform state with its initial wrong emission, then evaluate the last output on the failed input. Selecting the first two \(v\) bits is sufficient, as argued above.
- If the first nonzero value is at \(R-w\), there is no inactive step before the end. The terminal queue consists solely of the last \(w\) emitted bits. It is uniformly opposite exactly when the decoder reproduces the prescribed template: at each of those \(w\) steps feed it the queue with the earlier uniform bits followed by the opposite bits already emitted, and check that its output is again the opposite bit.
- If the first nonzero value is later, or there is none, a bit \(b_0\) is still in the terminal queue. The test fails.

These cases require no symbolic iteration of unknown feedback across an entire run. In the single-inactive-step case only two intermediate bits are needed.

## Find the last reset of the run code

Between complete runs the one-bit code is an arbitrary deterministic Boolean map. The evaluations on code zero and one just described determine whether that map is identity, toggle, or a constant reset. The last reset and parity of subsequent toggles suffice to evaluate the code. To find a last reset and count toggles, one can test and count their run indices in polynomial time as follows.

For nonconstant affine \(B\), each complete run is either one or two aligned blocks of size \(M=2^p\), where \(p\) is the least supported clock bit. Let \(n\) be its starting block. The validity of the start and the choice \(R=M\) or \(2M\) use a constant number of affine values at \(n-1,n,n+1\). Split those and any shifted sample addresses by their constant-offset carry partitions. A run-relative fixed clock sample becomes a quadratic in the free high bits of \(n\) when its state is prescribed up to the sign \(b_0\), because that sign is affine in \(n\).

The first-case discrepancy test is a test for a nonzero on a fixed run-relative prefix, split into its low-offset dyadic subcubes. Evaluate all weight-at-most-two samples on each subcube. The zero condition becomes an affine system and one quadratic equation: every sample shares the same pure high quadratic part. On carry partitions this remains true across the at most two blocks, because their free high bits are copied to the same places. The prescribed-template test in the third case has the same property. Throughout that template each state bit is \(b_0\) or \(1-b_0\), so its linear part in the free high bits is independent of the template position. In the second case enumerate the values of the two intermediate feedback bits to avoid composing polynomials. For each choice only constantly many additional quadratic equations are needed. The canonical inactive bit is one more endpoint sample.

Consequently the reset and toggle predicates are Boolean combinations of constantly many affine systems and quadratic equations on each polynomially enumerated address part. Gaussian elimination and quadratic character sums count their occurrences in any interval. Binary search locates the last reset. The parity count then evaluates the remaining toggles. [Quadratic counting and block elimination](quadratic-block-elimination.md)

Process clipped first and last runs directly by the constant-sign core algorithm. For each complete run the stored bit represents whether its entering queue is uniform in the current sign. Compute the actual endpoint of the final complete run from its code using the constant-sign algorithm (uniform case) or the inactive canonical value. If there is no complete run, at most the two clipped boundary runs are needed. This evaluates the closed core, but does not by itself evaluate the triangular tail below it.

This is a written theorem for runs of length at least \(w+1\). It does not treat the critical equality \(M=w\) with possible double runs, or the shorter aligned blocks that may occur when \(M<w\).
