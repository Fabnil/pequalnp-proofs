# Fresh high bits and a persistent low register

Consider letters
\[
(a,y)\longmapsto \bigl(\tau(t),\Phi(a,y)\bigr)
\]
on a full binary chain, with \(k\) fresh high bits \(a\) and \(s\) persistent low bits \(y\). The map \(\Phi\) is fixed, ordered and has degree at most \(d\). The value \(\tau(t)\) can be evaluated in polynomial time from the address. This differs from the ordered rectangular model in which the freshly written bits are below the persistent register.

## Two high bits remove quadratic persistence

The projection of \(\Phi\) onto its highest \(j\) output bits is an ordered rectangular map from \(s+k\) input bits to \(j\) output bits. An input bit at index \(i\), counted from the least significant end, can affect this projection only if
\[
i\ge s+k-j-d+1
\]
by the breakpoint support bound. Thus those \(j\) high output bits depend only on \(a\) and on the highest \(\max(0,j+d-1-k)\) old bits of \(y\). [Rectangular influence bound](ordered-rectangular-influence.md)

If \(k\ge d\), each transition reduces the previously required persistent prefix by at least \(k-d+1\) bits. After
\[
L=\left\lceil \frac{s}{k-d+1}\right\rceil
\]
letters the persistent output is independent of the initial persistent state, conditional on the first high field and subsequent \(\tau\)'s. In particular two freshly written high bits suffice at degree two.

For a suffix longer than \(L\), start the simulation \(L\) layers before its terminal layer. The actual high field at that layer is the preceding value of \(\tau\). Use any persistent low field there and simulate only those last \(L\) letters. If the queried suffix has length at most \(L\), simulate it from its given state. The final high field is the last value of \(\tau\) for a nonempty suffix. This gives a uniform polynomial-time suffix-safe cut on safe graphs even if the width and horizon are exponential and the rank is arbitrary.

## Exact critical width and a surjectivity restriction

With one fresh high bit and degree two, every output prefix can depend on the persistent prefix of the same length. This could retain memory indefinitely. Write \(a\) for the high bit, \(A\) for the highest persistent bit and \(z\) for the remaining bits. The map
\[
\Phi(a,A,z)=\bigl(a,\ Az+a(A+z)\bigr)
\]
is understood coordinatewise over \(\mathbb F_2\). At \(a=0\) the lower output is \(Az\), and at \(a=1\) it is \(A\lor z\). Both are ordered on the respective \(a\)-blocks, and the high output separates those blocks. Whenever \(a\) changes in the incoming sequence the lower vector \(z\) is preserved. If \(a\) repeats, it is reset to all zeros for \(a=0\) or all ones for \(a=1\). With a constantly alternating clock and opposite starting \(A\), any initial \(z\) persists for the entire word.

There is nevertheless a restriction on which rows can preserve their own bit. For a particular output row let \(p\) be the \(r+1\) higher input bits, including the fresh bit; let \(x\) be the old persistent bit at this row. By projection and degree two the row is \(A(p)x+B(p)\), with \(A\) affine. Within any fixed higher output prefix, at most one input prefix \(p\) can have \(A(p)=1\). Two such input prefixes would both produce a transition from zero to one in this row, forcing an intervening decrease while the higher output prefix is unchanged.

If \(A\ne0\), its support has at least \(2^r\) points. There are at most \(2^r\) higher output prefixes. Thus every one is attained, and each fibre has exactly one prefix where \(A=1\). At such an active input prefix the two values of \(x\) attain both values of the output row, so the prefix including this row is also surjective. In particular, once an upper projection is not surjective, every lower row is an overwrite depending only on strictly higher inputs. These arguments leave the general one-high-bit model open and distinguish it from the bounded forgetting result for \(k\ge2\).
