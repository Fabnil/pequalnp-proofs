# Fixed polynomial-hierarchy bounds at degree equal to the characteristic

In a binary-indexed word of Boolean nondecreasing letters, fix a uniform bound \(K\) on all letter fibre sizes and a common consecutive state-block partition of width at most \(k\). At each block boundary assume the output prefix depends on the raw input prefix of that length. Over a fixed prime field \(\mathbb F_p\), suppose the decoder is explicitly given with joint degree \(d\le p\). Then arbitrary interval endpoints, rank-one testing, and the canonical suffix cut for a polynomial-time taboo test are in \(\mathsf{FP}^{\Sigma_E^{\mathsf P}}\) for fixed \(E=E(p,d,K,k)\). This includes ternary cubics with three-point fibres and no full-product rank assumption. Both state count and horizon can be exponential.

The [arithmetic band theorem](odd-field-radix-bands.md) provides a bounded number of exceptional short blocks and long bands whose update is
\[
  X\longmapsto \left\lfloor\frac{X+r2^b}{c}\right\rfloor
\]
on a \(b\)-bit band, with \(c\le K\) and \(0\le r<c\) determined by clock and higher prefix. It also shows that the odd part of \(c\) is a \(p\)-power at most \(d\). At \(p=2\) or \(d<p\) the divisors are dyadic. The case \(p\) odd and \(d=p\) can also allow \(c=2^\alpha p\).

## A non-dyadic divisor fixes its band

If \(b<p+\lfloor\log_2K\rfloor\), treat the entire band as an exceptional block of bounded width. Consider a longer band and its bottom output bit. Suppose that at one setting of the clock and higher prefix its divisor is \(c=2^\alpha p\). Write \(x_i\) for raw band bits numbered from the bottom, and put
\[
 Y=\left\lfloor\frac{X+r2^b}{2^\alpha}\right\rfloor,\qquad
 R=\lfloor Y/2\rfloor\bmod p.
\]
The bottom output bit is the parity of \(\lfloor Y/p\rfloor\). Since \(Y=2\lfloor Y/2\rfloor+x_\alpha\) and \(0\le R<p\), this bit equals
\[
 [R>(p-1)/2] + x_\alpha [R=(p-1)/2].
\]
The value \(R\) is an affine \(\mathbb F_p\)-form in the raw band bits strictly above \(\alpha\), with every coefficient nonzero. This follows from the binary expansion of \(Y\), using \(b>\alpha\), with the entering term \(r2^{b-\alpha-1}\) contributing a constant.

Any residue test in \(R\) has degree at most \(p-1\). In the equality test \([R=(p-1)/2]=1-(R-(p-1)/2)^{p-1}\), every product of \(p-1\) distinct higher raw bits has coefficient \(-(p-1)!\) times their nonzero weights. Each is nonzero in \(\mathbb F_p\). Thus the bottom row has at least one degree-\(p\) pure band monomial, and every such monomial contains \(x_\alpha\) as its least significant raw variable. The band's length ensures that there are at least \(p-1\) higher raw bits. A dyadic divisor gives a raw bit copy or a constant in this row and has no such monomial.

The joint degree bound \(p\) makes the coefficients of degree-\(p\) pure band monomials independent of the clock and higher raw prefix. Therefore the divisor cannot be dyadic at any other setting. The least significant variable appearing in its nonzero degree-\(p\) monomials identifies \(\alpha\), so the same exact divisor \(2^\alpha p\) is forced throughout the band. This case is recognizable by inspecting the bottom row's squarefree monomials. The row's description may still specify a different entering remainder at every address.

## Evaluating the fixed divisor

Use the mixed-radix threshold test of the arithmetic band theorem. At each slot \(t\) and target layer \(T\), the key backward threshold modulo \(B=2^b\) is now \(h c^{T-t-1}\bmod B\). The exponent is explicit and binary modular powering is polynomial. Compute the entering remainder from the higher-prefix point evaluator, test whether the slot is decisive, and find the latest decisive slot with existential queries over the higher-prefix oracle. The threshold arithmetic and the final binary search are the same as for the general radix case. If there is none, compare the initial band against the threshold carried to its starting layer.

Variable dyadic bands are evaluated from their last \(b\) nonidentity slots as before. Short exceptional blocks are evaluated by a bounded number of width reductions on ordered chains. There are only constantly many components, so all of these operations introduce only a fixed number of extra existential levels.

The numeric threshold rule and the ternary digit formula are checked in Lean. The leading-coefficient argument and the fixed-divisor complexity reduction are written proofs. [Lean arithmetic](OrderedRadixBand.lean)
