# Polynomial trajectories on ordered binary chains through ten state bits

Fix \(d\le 10\). Let \(t\) be a binary layer address and \(x\) a \(d\)-bit raw state ordered numerically. Every output coordinate of a transition \(F(t,x)\) is given by a polynomial of total degree at most two over \(\mathbb F_2\) in the combined \(t,x\) bits. Assume \(F(t,\cdot)\) is nondecreasing for every legal layer. The algorithm receives this decoder, a binary horizon, binary query bounds \(s\le e\) and an initial raw state. It computes \(F(e-1,\cdot)\circ\cdots\circ F(s,\cdot)\) on that state in deterministic time polynomial in the combined input bit length, including the address and decoder lengths. The interval may contain exponentially many letters. A polynomial-time terminal predicate gives a polynomial-time canonical suffix-safe cut on safe instances in the same model.

## Completeness of the scale split

Use the [six-bit theorem](sixty-four-state-polynomial.md) and its structural reduction on aligned clock cubes. The [low-polar-rank compiler](low-polar-full-decoder.md) handles low feedback polar rank. At high rank, fix the invariant upper prefix and use the canonical fibre and tail theorems. Identity and absorbing cores are covered by the existing scale-independent algorithms, as used in the six-bit theorem. The remaining core has one control bit and \(w\in\{6,7,8,9\}\) raw register bits. Write \(n=w-1\) and let \(M\) be the least supported bit weight of the affine activity sign. Constant sign is covered separately by the [canonical active-core compiler](closed-active-core-compilers.md).

| Raw register \(w\) | \(M=1,2\) | \(M=4\) | \(M=8\) | \(M=16\) | \(M\ge32\) |
| --- | --- | --- | --- | --- | --- |
| 6 | short | strict medium | 16-letter complementary theorem | long | long |
| 7 | short | strict medium | 16-letter complementary theorem | long | long |
| 8 | short | strict medium | exact raw length | long | long |
| 9 | short | exact doubled length | critical shortened length | rank-three packets | long |

- The [short and exact-doubled theorem](overwrite-double-shortened-length.md) handles \(2M\le n\). Its long-run compiler handles \(M\ge2w\).
- The new [strict-medium theorem](strict-medium-polynomial.md) handles \(M<n<2M\) for fixed \(w\), with no restriction on the mixed rank or subsequent sign weights.
- The [complementary packet theorem](width128-strict-complementary.md) handles \(w=6,7\), \(M=8\), including both options for the activity coefficient at weight 16. Its strict 16-letter case uses a finite exhaustive C++ check.
- The [exact raw length theorem](exact-queue-length-polynomial.md) handles \(w=M=8\). The [critical shortened theorem](strict-critical-rank-three.md) handles \(n=M=8\).
- For \(w=9,M=16\), use aligned 32-letter packets. The second 16 letters have constant sign and valid input in shortened coordinates. By the [constant-run rank estimate](strict-critical-rank-three.md#constant-runs-of-at-least-twice-the-shortened-length), their shortened rank is at most three because \(16=2n\). The output decoration is a function of those shortened coordinates at the endpoint. The fixed-length packet has a bounded affine profile and one common quadratic scalar bit, so the [rank-three event algorithm](constant-profile-quadratic-bridges.md) applies.

For fixed \(d\) the small clipped packets cost constant time. Compose the exact raw outputs across polynomially many aligned cubes and use the [canonical triangular-tail lift](canonical-core-tail-lifting.md) in the high-rank branch.

## An input family beyond the previous width-128 regimes

Take \(w=6\), \(M=4\), \(R=2^k\) with \(k\ge8\), and write \(t=RH+8v+r\) with \(0\le r<8\). Use \(B=r_2+H_0+H_1+H_2\) and zero state taps in the feedback. For \(2\le h\le k-3\) choose at least \(3h\) bits of \(H\) and take the scalar clock
\[
q(H,v)=v_0v_1+\sum_{i<h}H_i v_i+\sum_{i<h}H_{h+i}H_{2h+i}.
\]
The mixed rank is \(h\) and the pure high polar rank is \(2h\). The local discrepancy retains the pure coarse term \(v_0v_1\). Odd plateau boundaries include both flips and nonflips, while every even-to-odd boundary flips. The new theorem evaluates arbitrary given binary intervals in this family, including intervals spanning exponentially many plateaus with unbounded carry lengths. For each fixed raw input width, the algorithm is uniform in the polynomial coefficients and binary interval.

The complexity theorem and the scale split are proved in text. Lean checks the [two-order leading-coordinate test](TwoOrderLeading.lean) used by the new event search. The earlier finite C++ check and the [two-order replay](two-order-replay.log) have their own reproducible sources. The [all-fixed-width theorem](fixed-width-quadratic-trajectories.md) supersedes the finite scale split.
