# Modular weight in ordered programs with bounded occurrences and identity on zero

An ordered branching program on a chain of width \(w\) starts at a fixed state, reads a fixed list of bit indices, and at each instruction applies one of two nondecreasing maps of the chain. The program accepts when its final state belongs to a fixed subset of the chain. Suppose every instruction is the identity on bit zero and that each input bit occurs at most \(R\) times. Identity clock instructions can be omitted. There is no requirement that any two passes read the bits in the same order.

**Theorem.** Fix integers \(R\ge 1\) and \(p\ge 2\). If such a program on \(N\) input bits tests whether the Hamming weight is divisible by \(p\), then with \(C=\binom{2R}{R}\),

\[
N < R\,4^{wR}(C+1)^{C(w+p)+1}.
\]

In particular, its width is \(\Omega_{R,p}(\log N)\). The theorem also applies to a fixed nonconstant Boolean predicate of the weight modulo \(p\).

**Proof.** If the stated inequality fails then the input length is at least the modulus. A nonconstant predicate on its residues depends on every raw bit, so every bit occurs at least once. Classify a bit by its occurrence count \(s\le R\) and the ordered tuple of its maps on one at those occurrences. There are at most \(R4^{wR}\) classes, since a nondecreasing self-map on a \(w\)-point chain has \(\binom{2w-1}{w}\le 4^w\) possibilities. If the displayed strict inequality fails, some class contains at least \((C+1)^{C(w+p)+1}\) bits.

Order that class by the time of the first occurrence of each bit. Color each pair in that order by the interleaving of its two lists of \(s\) occurrence times. This needs at most \(\binom{2s}{s}\le C\) colors. For \(m=w+p\), a complete graph on \((C+1)^{C m+1}\) vertices with \(C\) colors has a monochromatic set of \(m\) vertices. Indeed, choose \(C(m-1)+1\) successive pivots, each time keeping a largest class of unused vertices of one edge color to the pivot. If the current reservoir has at least \((C+1)^j\) vertices with \(j\ge 1\), the next has at least \((C+1)^{j-1}\). At least \(m\) of the pivots have the same retained color, which colors every edge between them.

Write \(t_i^a\) for the time of occurrence number \(a\in\{1,\ldots,s\}\) of the \(i\)-th chosen bit. For any two slots \(a<b\), monochromaticity implies that exactly one of the following holds.

1. Every slot-\(a\) occurrence precedes every slot-\(b\) occurrence.
2. The time intervals \([t_i^a,t_i^b]\) are disjoint and ordered by increasing \(i\).
3. Those intervals are disjoint and ordered by decreasing \(i\).

To see this, compare \(i<j\). If \(t_i^b<t_j^a\) or \(t_j^b<t_i^a\), the same comparison holds for every pair by monochromaticity. If neither holds, both cross comparisons place the slot-\(a\) occurrence before the slot-\(b\) occurrence.

Group two slots when they have the second or third relation. The groups are intervals of slots. Grouping of \(a<c\) implies the same direction for \(a,b\) and \(b,c\) whenever \(a<b<c\), by containment of the corresponding time intervals. Conversely, if \(a,b\) and \(b,c\) are grouped, their directions agree since both determine the strict order of the slot-\(b\) occurrences. In the increasing case \(t_i^c<t_j^b<t_k^a\) for any \(i<j<k\), forcing the increasing relation for \(a,c\) by monochromaticity. The decreasing case uses \(i>j>k\). There are at least three chosen bits because \(w\ge 1\) and \(p\ge 2\). Consequently each group contains, for each chosen bit, a single uninterrupted block in the subsequence of chosen occurrences. Distinct groups run serially. Inside a group the blocks follow the common direction of that group. A group consisting of one slot uses the common order of occurrences at that slot.

Fix all bits outside the chosen set to zero. They contribute identity maps. In each group all chosen bits with value one apply the identical map \(G_j\), the composite of their maps over that group's slots, and all chosen bits with value zero apply the identity. Thus, for weight \(t\) within the chosen set, the full chronological sequence of group products is \(G_1^t,\ldots,G_u^t\). On a chain of width \(w\), any nondecreasing self-map \(G\) has \(G^{w-1}=G^w\). Starting at any state, the orbit after its first comparison is increasing or decreasing, with at most \(w-1\) strict steps and no departures from a fixed point. In particular the program's final state is identical for all assignments of weights \(w-1,w,\ldots,w+p\) in the chosen set. These weights realize every residue modulo \(p\), which gives the contradiction. \(\square\)

For a fixed forced cut probe one can run the suffix from the probe state and test membership in the forbidden endpoint set. If the entire ordered program on an \(M\)-point chain has rank at least \(M-h\) on each input, the usual displacement bound puts all these suffix trajectories inside a chain of width at most \(2h+1\) around the probe. Clamping every suffix letter to that chain preserves each trajectory, and preserves the identity branch. Thus the same hypotheses on the suffix's bit occurrences imply \(h=\Omega_{R,p}(\log N)\) for a cut label computing modular weight or its complement.

The identity-on-zero condition is used when erasing every unchosen occurrence. The proof also allows fixed maps before or after the whole branching program because they can be absorbed into the starting state and final acceptance mask. Arbitrary fixed nonidentity maps between instructions, nonidentity zero branches, and instructions jointly reading several bits require additional arguments.

Barrington and Straubing reduce bounded-occurrence monoid programs to sweeping programs, and handle nonidentity maps between occurrences via interval-product colors in Lemmas 3.1–3.2 and 4.1. Here the identity on zero allows erasing the gaps directly. The quantitative estimate uses the resulting serial powers and the stabilization exponent of the ordered transformation monoid. [Barrington and Straubing](https://www.cs.umd.edu/~gasarch/TOPICS/ramsey/superlinearbp.pdf)

- [Barrington and Thérien, Finite monoids and the fine structure of NC1](https://doi.org/10.1145/28395.28407)
- [Thérien, Programs over aperiodic monoids](https://doi.org/10.1016/0304-3975(89)90051-0)
- [Talebanfard dissertation, discussion of read-once Ramsey arguments](https://pure.au.dk/ws/files/429015226/Navid_Talebanfard_dissertation.pdf#page=16)
