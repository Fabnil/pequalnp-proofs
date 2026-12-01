# Exact affine separation reduces to total code membership

Fix \(U\subset V\subseteq\mathbb F_2^n\) with \(\dim V=\dim U+1\). Let \(\chi:V\to\mathbb F_2\) be the class bit with kernel \(U\), and write
\[
\lambda=\lambda(U,V)=\min\{\operatorname{wt}(b):b\cdot x=\chi(x)\text{ for all }x\in V\}.
\]
Equivalently, this minimizes the weight on \(U^\perp\setminus V^\perp\). A promised separator takes all \(n\) raw coordinates and must distinguish \(U\) from \(V\setminus U\). Its behavior outside \(V\) is arbitrary. For a code \(C\), let \(B(C)\) be the minimum maximum weight of a generating set of \(C^\perp\).

## Deterministic localization with constant loss

Given matrices describing \(U,V\), there is a deterministic polynomial-time construction of spaces \(\widehat U\subset\widehat V\subseteq\mathbb F_2^M\), \(M=O(n^2)\), with coordinate projection \(\rho\) onto the original word. It satisfies

- \(\rho(\widehat V)=V\) and \(\widehat U=\rho^{-1}(U)\cap\widehat V\).
- \(\widehat V\) is defined by homogeneous equations of width at most three and bounded variable occurrence. All fibers of \(\rho:\widehat V\to V\) have the same size.
- For an absolute \(c>0\), \(c\lambda\le\lambda(\widehat U,\widehat V)\le\lambda\). Also \(\lambda(\widehat U,\widehat V)\le B(\widehat U)\le\max(3,\lambda(\widehat U,\widehat V))\).

Consequently, if a depth-\(d\), size-\(s\) circuit gives the promised separator, then membership of \(\widehat U\) is computed on all \(M\) raw bits by a circuit of depth at most \(\max(d+1,2)\) and size \(s+O(n^2)\). It checks the supplied local coordinates and runs the old circuit on the old ports. Constructing a completion of these coordinates in constant depth is not a premise of this implication.

### Local checks

Choose a basis of \(V^\perp\) and put one flow gadget at each basis row, with no shared edge variables. If a row has support \(I\), place each \(i\in I\) at a different vertex of a connected graph \(H_I\) of bounded degree \(\Delta\) and edge expansion \(h>0\) independent of \(I\). The graph has \(O(|I|)\) vertices. Extra vertices carry charge zero. An explicit choice is a Margulis–Gabber–Galil graph on \(\mathbb Z_q^2\) with \(q=\lceil\sqrt{|I|}\rceil\), discarding loops and retaining parallel edges as distinct ports. The degree is bounded by eight and the spectral gap gives a fixed positive edge expansion. A row of length one can use its unit equation. [Gabber and Galil](https://doi.org/10.1016/0022-0000(81)90040-4)

Let \(\partial_I\) be the binary incidence map. For row \(I\) introduce an edge word \(z_I\) and require \(\partial_I z_I=\operatorname{charge}_I(x)\), where a charged vertex for \(i\) has value \(x_i\). This is the usual Tseitin incidence system with the charges read from input coordinates. For any connected graph the image of the incidence map is exactly the even-parity vertex words. Summing the rows proves necessity. For sufficiency pair the odd vertices and sum the edge indicators of paths joining each pair. Therefore the system is feasible exactly when \(\sum_{i\in I}x_i=0\). Every fiber is an affine translate of \(\ker\partial_I\), independent of the charges. The maximum check width is \(\Delta+1\). [Tseitin equations and expansion](https://doi.org/10.1145/3675668)

### Recovering a short old equation

Let a linear form \((b,(a_I)_I)\) on the extended coordinates represent \(\chi\circ\rho\) throughout \(\widehat V\). Restrict to \(x=0\) and vary the internal edge word of one gadget in \(\ker\partial_I\). This forces \(a_I\) to annihilate that kernel, so it is in the transpose image. Thus \(a_I=\delta(S_I)\) for some vertex set \(S_I\), where \(\delta(S_I)\) is its edge cut. Choose the smaller side, whose size is at most \(\operatorname{wt}(a_I)/h\). On every word of \(\widehat V\),
\[
  a_I\cdot z_I
    =\sum_{v\in S_I}(\partial_I z_I)_v
    =\sum_{i:\,\text{vertex of }i\in S_I}x_i.
\]
Every internal edge contributes twice in the first equality. Complementing \(S_I\) preserves this sum since the total charge is zero. Hence the extended form of weight \(w\) gives a form of weight at most \(\max(1,1/h)w\) on the original ports. Conversely, every old separator extends by zero on the new coordinates.

Split each constant-width local check into a chain of width-three equations. A new chain coordinate is the sum of at most \(\Delta+1\) previous coordinates, so replacing it in any linear form costs at most that constant factor. The chains are uniquely determined by their inputs. Duplicate frequently used coordinates and enforce equality by a chain of binary equations. A copy represents the same linear form as its original and cannot reduce the minimum representation length. Using a separate copy per occurrence gives constant occurrence and maintains \(O(n^2)\) variables and tests. All builds use the given check matrix and explicit small graphs. They do not require knowledge of \(\lambda\).

After these conversions \(\widehat V^\perp\) has a width-three generating set. Adding any minimum representative for \(\chi\circ\rho\) generates \(\widehat U^\perp\). Every generating set for \(\widehat U^\perp\) must include a word outside \(\widehat V^\perp\). This proves the two bounds for \(B(\widehat U)\). For the circuit claim, AND the old separator with the conjunction of the local checks defining \(\widehat V\). A width-three check is a CNF of at most four clauses. Their shared top AND takes one layer, and projecting old ports is wiring.

## Consequence for the exact circuit question

For every proper code \(C\),
\[
B(C)=\max_{a\notin C}\lambda(C,C+\langle a\rangle).
\]
Indeed, the dual words of weight at most \(t\) span \(C^\perp\) exactly when their common kernel is \(C\). If the span is proper, choose \(a\) in its kernel outside \(C\). This gives a relative distance greater than \(t\).

It follows that the following two assertions about nonuniform families are equivalent.

1. Polynomial-size \(\mathsf{AC}^0\) membership of a binary linear code implies \(B(C)=(\log n)^{O(1)}\).
2. Polynomial-size \(\mathsf{AC}^0\) exact separation of \(U\) and \(V\setminus U\) on its promise implies \(\lambda(U,V)=(\log n)^{O(1)}\).

To use assertion 2 for assertion 1, select a maximizing coset and restrict the membership circuit to its promise. To use assertion 1 for assertion 2, localize the promise with the deterministic construction. The polynomial enlargement of the input length and the constant loss in relative distance preserve the predicted bound. The larger space can always have width-three checks of bounded occurrence. This relates total code membership to Rossman's semantic-invariance question and the exact version of parity prediction from linear advice. In the latter interpretation the raw coordinates on \(V\) are the advice linear forms, and \(\lambda\) is the fewest forms needed to XOR to the target. The full bounded-indistinguishability conjecture asks for small correlation, even for inexact distinguishers. The equivalence above concerns exact computation. The cited exact parity prediction problem would imply the corresponding inner-product lower-bound conjecture by Proposition 4.7. [Rossman, §5.3](https://www.math.toronto.edu/rossman/invariant.pdf) · [Bogdanov et al., full version](https://eccc.weizmann.ac.il/report/2021/093/revision/1/download/)

For that implication, suppose the binary inner product \(x\cdot y\) admits a small \(\mathsf{AC}^0\) circuit over a bottom layer of \(s\) parities. On fixing \(y\), the \(x\)-linear parts of the bottom parities are unchanged. At most \(\sum_{i<k}\binom{s}{i}\) distinct functionals are sums of fewer than \(k\) such parts. For \(k=\Omega(n/\log(s+2))\) sufficiently small, this is less than the \(2^n\) possible targets \(x\mapsto x\cdot y\). Choose one of the remaining \(y\). Exact computation forces its functional to descend to the subspace of possible bottom outputs. The top circuit separates those outputs with relative distance at least \(k\), and the localization gives a total membership circuit with \(B\ge c k\). This is the exact case of the cited barrier combined with the width reduction.

## Unique completion with a logarithmic loss

The flow gadgets have cyclic freedom. A different construction has a unique extension for each raw word in \(V\). Its minimum relative weight is at least \(\Omega(\lambda/\log(n+1))\) for a suitable choice of orders. This is useful when a later witness construction needs a bijection rather than an equal number of extensions.

Choose an information set \(I\) whose coordinate forms on \(V\) are a basis of \(V^*\). Each other raw coordinate \(x_j\), as a form on \(V\), is the sum over a unique \(I_j\subseteq I\). Independently and uniformly order each \(I_j\). Add a wire for every nonempty proper prefix sum. Check these wires using consecutive XOR equations, with the final sum equal to \(x_j\). A zero or one member set uses just the unit or equality test. Let \(M\le n+n^2\) be the resulting length, and let \(\lambda'\) denote the relative minimum on the extended spaces. Then for every positive integer \(k\),
\[
\Pr[\lambda'\le k]\ \le\ 2^{-\lambda}\bigl(2(n+1)(M+1)\bigr)^k.
\]

To prove this, fix a proposed representation with at most \(k\) old and new coordinates. For each row \(j\), the XOR of its selected prefixes is the sum over a uniform subset \(A_j\subset I_j\) of a size determined by the selected prefix positions. If this is more than half of \(I_j\), complement the subset and put the single raw form \(x_j\) on the other side of the equation. Now the chosen random sets have sizes \(t_j\le |I_j|/2\). Together with the selected old coordinates, the offset uses at most \(k\) old forms, as each active row accounts for at least one selected prefix. Express the remaining target in the information basis and call its coefficient vector \(b\). Then \(\operatorname{wt}(b)\ge\lambda-k\).

Replace each of the uniform \(t_j\)-element sets by independent Bernoulli choices with probability \(t_j/|I_j|\), conditioned on the total being \(t_j\). Each event conditioned on is a binomial mode of probability at least \(1/(n+1)\). Before conditioning, the XOR of the resulting subsets has independent bits on the information coordinates and each bit is one with probability at most one-half. The probability it equals \(b\) is at most \(2^{-\operatorname{wt}(b)}\). Restoring the independent row conditions costs at most \((n+1)^k\) in this probability. There are at most \((M+1)^k\) proposed supports, which proves the claimed bound. Every such graph of prefix sums projects bijectively onto \(V\). Equal copies can again bound occurrences without reducing \(\lambda'\). Only the random choice of orders is used in the bound. For example, an unchosen order could expose exactly the desired half-word parity as one wire when the sole check on \(V\) is even parity.

## A limit on reductions from parity

Suppose \(C\) has minimum nonzero weight at least \(\epsilon n\) for fixed \(\epsilon>0\), and \(a\notin C\). Consider any map \(F:\{0,1\}^q\to\mathbb F_2^n\) taking each even word into \(C\) and each odd word into \(a+C\). For neighboring inputs the output difference lies in \(a+C\). There is at most one vector \(b\) in that coset of weight less than \(\epsilon n/2\), because the difference of two would violate the minimum distance. If there is such a vector choose one coordinate \(i_*\) where it is one. Let \(I_i\) be the average sensitivity of the \(i\)-th output bit under uniform inputs. Every input edge contributes either a change to \(i_*\) or at least \(\epsilon n/2\) changes overall. Hence
\[
q\le I_{i_*}+\frac{2}{\epsilon n}\sum_i I_i.
\]
The first term is omitted if there is no light vector. Boppana's bound gives \(q=O_{d,\epsilon}((\log(s+2))^{d-1})\) if the output bits share a size-\(s\), depth-\(d\) \(\mathsf{AC}^0\) circuit. The bound also holds up to a factor \(1/(2\eta)\) when the map takes a \(1/2+\eta\) fraction of inputs into their correct coset. A uniform neighboring pair has both endpoints correct with probability at least \(2\eta\), so at least that fraction of edges certifies the same inequality.

This makes the limitation apply to nonlinear coordinate maps as well as sparse XOR substitutions. It is relevant even when the larger promise \(V\) has a constant-width generating set for \(V^\perp\). Take an asymptotically good binary LDPC code \(V\), and choose a coset of \(V^\perp\) at distance \(\Omega(n)\) by counting Hamming balls, since \(\dim V=\Omega(n)\). Use its representative for \(\chi\) and set \(C=V\cap\ker\chi\). This pair has \(\lambda=\Omega(n)\) and \(C\)'s minimum distance is still linear. The sensitivity calculation concerns preprocessing into the two cosets. The problem of lower bounding a circuit reading the code coordinates directly remains separate. [Boppana's average-sensitivity bound](https://doi.org/10.1016/S0020-0190(97)00131-2) · [Sipser and Spielman, expander codes](https://doi.org/10.1109/18.556667)

## Lean verification

Lean proves that connected incidence maps have exactly even charges in their image, a linear form valid on all completions must annihilate each row's circulation space, and a simultaneous replacement by forms on the raw coordinates preserves the represented value with the stated support loss. The support theorem takes the expansion inequality as a hypothesis. The explicit expander choice, the circuit consequences, and the probability bound for the unique-completion variant are proved in the text. Lean separately checks uniqueness of the prefix traces. [Finite localization](LocalLinearPromise.lean)

In the fork checkout containing these sources, use the project toolchain and pinned Mathlib.

```sh
cd lean
lake exe cache get
lake env lean --root=../research ../research/LocalLinearPromise.lean
lake env lean --root=../research ../research/CosetParityDistinguishing.lean
```

The accompanying audit records the axiom dependencies for the finite theorems.
