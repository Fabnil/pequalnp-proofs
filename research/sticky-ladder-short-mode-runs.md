# Polynomial products for sticky ladders with bounded mode runs

Consider either of the \(B\)-guard and \(G\)-guard cases of the [mixed sticky active ladder](mixed-sticky-active-ladder.md), with every output row through the penultimate one active. Suppose consecutive runs of the affine highest AND/OR mode have length at most a fixed constant \(K\), and \(s\ge K+3\). Then all suffix trajectories are computable in deterministic polynomial time for binary horizons. For example, if the least significant nonzero mode coefficient is at a fixed index \(k\), then the maximum run length is at most \(2^{k+1}\). Consecutive blocks of length \(2^k\) are constant and each consecutive even-odd pair has opposite modes.

## Locate the first inactive step

This part does not require the bound on mode runs. Under either guard, the active map shifts a register \(r\) whose head must equal \(g(t)=1-m(t)\). In the \(G\)-guard case the bit \(B\) outside the shifting register is preserved. The first three bits of \(r\) cover all potentially time-varying feedback coefficients. By the deep-derivative restriction, the appended bit on an active path is a fixed linear combination of the remaining register bits, plus a quadratic function of the clock and those first three bits. In the \(G\)-guard case the preserved \(B\) is another fixed parameter in that function.

Verify the initial first three guard values at their corresponding next clock addresses. A failure yields an actual inactive step within three direct steps. For a shorter suffix simulate it directly. Otherwise consider a hypothetical path in which, at clock \(t\), the first three register bits are \(g(t),g(t+1),g(t+2)\). The remaining tail \(v\) obeys a linear shift recurrence with fixed matrix \(M\):
\[
 v_{j+1}=M v_j+\epsilon\, f(t_0+j),
\]
where \(t_0\) is the requested starting address, \(\epsilon\) is the last-position vector, and \(f(u)\) is quadratic in the bits of the three nearby absolute addresses \(u,u+1,u+2\). This follows by evaluating the feedback with the prescribed leading bits and setting the deep tail to zero to obtain just the forcing term.

The projected motion is correct up to the first failure
\[
\operatorname{head}(v_j)\ne g(t_0+j+3).
\]
In fact, on a matching step the leading part shifts and receives precisely the required next bit from the tail. If a first failure occurs, the raw state at that step is still exactly the prescribed leading part and computed tail. The bad bit is now supplied to the last leading slot and reaches the true guard within three steps. Direct simulation from that raw state reaches the first inactive step. Restrict the search to failures that can reach the guard within the query, and simulate the final three steps directly if none occur.

The first-failure search can use the [weighted mismatch method](time-varying-fresh-high.md) with quadratic rather than affine forcing. Expand
\[
 v_j=M^j v_0+\sum_{0\le h<j}M^{j-1-h}\epsilon\, f(t_0+h).
\]
In a least-significant-first scan of the bits of \(j\), the second term sums over choices of the bits of \(h\). Track the borrow for \(j-1-h\) and the three carries for the fixed shifts \(t_0+h+i\), \(i=0,1,2\). The generated power bits multiply the matrix accumulator by \(M^{2^i}\). The shifted address bits update the monomial feature vector for \(f\). For each choice of current bits and carry states those two actions are linear on the tensor of matrix and feature accumulators. Summing the two choices of each \(h\)-bit works over \(\mathbb F_2\); discarding nonzero final borrow enforces \(h<j\). The bound on the degree of \(f\) and the fixed number of shifts give polynomial dimension. The direct term and the expected bit \(g(t_0+j+3)\) admit independent linear readouts with the same bit order. Consequently existence of a failed comparison in any interval of \(j\)'s is a polynomial-time span test on dyadic blocks. Binary search finds the first one, with the associated state value computed by the same representation at a known address.

## Reset schedules after the first inactivity

The short-run assumption matters after an inactive step. A reset writes a constant word except for its highest bit and last bit. In a subsequent active run of at most \(K\) steps, these constant bits reach the guard before the arbitrary previous last bit or newly appended bits. This uses \(s\ge K+3\).

For the \(B\)-guard, suppose the first inactive letter has mode \(a\). The new high prefix is all \(a\). All subsequent letters of mode \(a\) are inactive, and every intervening run of the other mode is active until the first return to \(a\). The active run is too short to dislodge the old head value before that return. Thus all resets occur exactly at the ticks of that original mode \(a\).

For the \(G\)-guard, let \((B,c)\) describe a state immediately after a reset, with \(c\) filling all upper positions below \(B\). The next reset occurs at the first tick of mode \(c\). In between, mode \(1-c\) is active and too short to dislodge the constant head. Because the active shift preserves \(B\), the next reset sends the type \((B,c)\) to \((c,B)\). If the current type is aligned \(B=c\), the resets are exactly the future ticks of that one mode. If the type is unaligned, the reset modes alternate and the resets are the beginnings of successive mode runs after the first such boundary.

In both cases each reset-to-reset word has at most \(K+1\) steps. Its high endpoint after reset is fixed by its type, independently of the input last bit. Therefore the effective map on the last bit is ordered and is identity or constant. Test for a constant by evaluating the bounded word on the two known raw endpoint states. Enumerate its possible length and mode pattern, including the preceding boundary condition. These are a fixed number of clock literals at nearby shifts; partition their carry cases. The bit comparisons and the endpoint conditions are a bounded-degree Boolean test in the remaining clock bits because the composition contains at most \(K+1\) joint-quadratic letters. Search for the latest constant reset-to-reset map by intervals and binary search. Its value, or the last bit at first reset if no such map exists, determines the last bit at the final complete reset. Recover the final reset address from the known mode schedule and simulate the incomplete tail of at most \(K\) letters.

This argument leaves the medium and long unbounded-mode-run regimes open. It does not allow arbitrary clock-selected deep feedback and does not require listing the exponentially many mode runs.
