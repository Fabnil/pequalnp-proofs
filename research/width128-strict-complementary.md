# Opposite low rank for strict eight-plus-eight packets on 128 and 256 states

Use the canonical independent-overwrite core with one control bit and a \(w\)-bit raw queue, for \(w=6,7\). At sign \(e\), a matching head shifts the queue and retains the control. A wrong head writes control \(1-e\) and the \(w-1\) upper queue bits equal to the old control. Write \(U\) for the \(w\)-bit upper output, including control. The new low bit is \(q+\lambda\cdot U\) over \(\mathbb F_2\), for any fixed \(w\)-bit tap vector \(\lambda\) and scalar clock bit \(q\).

Consider 16 steps of sign \(e^8(1-e)^8\). For **every** arbitrary 16-bit scalar clock word and its bitwise complement, both packet maps have rank at most four. If either has rank four, the other has rank at most two. The sharp complementary rank pairs \((3,3)\) and \((2,4)\) already occur for affine local clocks.

## Exhaustive check

The supplied [C++ replay](check-width128-strict.cpp) exhausts all \(2^w\) tap masks. For each it tabulates both constant-sign eight-step maps on all \(2^{w+1}\) states for each of the 256 eight-bit words. With \(A=2^{w-1}\), the upper output is \(Ac+(x\bmod A)\) when the head matches, and \(A(1-e)+(A-1)c\) otherwise. The code checks that every run table is nondecreasing and lists its complete image. For each two-run packet its exact image is the second map evaluated on the first image, with repetitions removed. Thus the rank computation needs neither an image heuristic nor a random sample. Run the compiled checker with argument `6` or `7` for the two widths.

Start with phase zero. Reflection \(x\mapsto2^{w+1}-1-x\) complements the old control and queue, changes the sign to its opposite, and complements the upper output. If \(\Lambda\) is the sum of the taps, replacing the scalar bit by \(1+\Lambda+q\) then complements the appended bit. Hence reflection permutes the complementary pairs of the two phases, and phase zero suffices. Each complementary pair has one first half mask less than 128, so the check examines exactly \(2^w\cdot128\cdot256\) pairs.

The observed sorted rank-pair counts are

| Ranks | 128 states | 256 states |
| --- | ---: | ---: |
| \((1,2)\) | 48,736 | 21,696 |
| \((1,3)\) | 12,960 | 19,520 |
| \((2,2)\) | 1,018,528 | 881,088 |
| \((2,3)\) | 963,552 | 2,070,976 |
| \((2,4)\) | 10,528 | 279,040 |
| \((3,3)\) | 42,848 | 921,984 |

[128-state replay](width128-strict-replay.log) · [256-state replay](width256-strict-replay.log). This is an exhaustive finite verification in C++, without a Lean certificate.

For example on 128 states with zero taps and phase zero, the affine word \(q(t)=t_1+t_2+t_3\) has image \(\{1,3,51,59\}\), whereas its complement has image \(\{0,60\}\). The affine word \(q(t)=t_2+t_3\) and its complement have the respective images \(\{0,48,112\}\) and \(\{1,15,63\}\). Each of these latter maps fixes its own image, so passage to arbitrarily long aligned repetitions does not force an alternative of rank at most two.

## Polynomial-time consequence

For sign with least supported bit of weight eight and sign bit of weight sixteen absent, every aligned 16-slot packet has the verified pattern, up to its initial phase. Put the high packet index in \(H\). The initial phase and the four high-low coefficients of the scalar feedback constitute at most five affine profile bits. The fixed pure low quadratic is part of the packet decoder. The pure high quadratic bit complements the scalar value at all 16 slots, exactly the paired alternative in the test. Thus the [opposite-low compiler](opposite-low-rank-alternative.md) evaluates the packet word and its exact endpoint in polynomial time. Clipped ends contain only constantly many raw letters. Actual doubled runs between distinct packets do not alter their table-level rank property.

If the sign instead uses the bit of weight sixteen, the aligned 32-slot pattern contains a central 16-slot constant-sign run. The shortened queue length is at most six, so this run meets the [complementary long-run bound](strict-critical-rank-three.md#constant-runs-of-at-least-twice-the-shortened-length), and the previous rank-two compiler applies. This gives a uniform polynomial evaluator in both branches of the canonical core with \(w=6,7\) and \(M=8\). The symbolic complexity argument is textual. The standard low-polar split, high-rank canonicalization, and canonical tail lift apply when this core is reached from the full jointly quadratic decoder.
