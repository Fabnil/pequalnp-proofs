# Exact width bound for every alphabet in the ordered-pair mask model

Each branch vertex has one of \(q\) colors. Each ordered pair has a color distinct from the two endpoint colors. One mask assigns the branch vertices to the two sides of the cut. A second mask assigns every ordered pair independently. A feasible left assignment determines the relation of allowable right assignments. Suppose every such residual is expressible by one of \(k\) stored relations composed with a simultaneous permutation of the right colors.

For any \(q\ge3\), if each side contains at least \(m\) branch vertices, then

\[
q^m\le kq!.
\]

The theorem permits an arbitrary branch index type and uses only \(m\) sampled vertices from each side. In the additive-mask tree with root weight \(3m\), the same lower bound holds if a node of weight greater than one has an additive split into children of smaller height. The proof reaches a node of weight in \([m,2m]\). The Lean file checks both the fixed-cut theorem `OrderedPairTernaryFloor.all_alphabet_floor` and the additive-mask theorem `OrderedPairTernaryFloor.additive_all_alphabet_floor`. The ternary case uses the previous cyclic selector. [Original Desk model](https://opengoat.com/c/pnp/t/304a138fff272dab30c316b2700ca5d5659a89832d540f3ada20015adc06e635.json).

## Every sampled left vertex has a right-assigned crossing pair

Choose two allowed right colors \(h_0,h_1\) and two distinct auxiliaries \(b_0,b_1\) outside that pair. Assign each sampled left vertex an arbitrary digit. Give each left-assigned crossing pair either \(b_0\) or \(b_1\), choosing a color different from its left endpoint. Give left-assigned pairs with two right endpoints \(b_0\) and handle pairs with two left endpoints using any color different from both. Every right branch vertex can therefore use either \(h_0\) or \(h_1\).

Take two left words that differ at a sampled vertex \(u\). Choose one right-assigned ordered crossing pair between \(u\) and a sampled right vertex \(v\). Set the pair color to the second word's digit at \(u\). Give \(v\) either \(h_0\) or \(h_1\), whichever differs from that digit. This pair is valid for the first word and violates the left endpoint of the second. All other right pairs can be extended independently. The two available right colors are necessary in this test because the desired pair color could coincide with a single fixed color of \(v\).

## A sampled left vertex has both orientations assigned left at every sampled right vertex

Fix all left branch colors to \(0\). Use baseline color \(1\) on every left-assigned pair except the two designated pairs through this vertex and each sampled right vertex. The two designated pairs encode one independent digit per sampled right vertex.

| Digit | Pair colors | Nonbaseline forbidden colors |
| --- | --- | --- |
| \(0\) | \(1,1\) | \(\varnothing\) |
| \(1\) | \(2,3\) | \(\{2,3\}\) |
| \(x\ge 2\) | \(x,1\) | \(\{x\}\) |

The zero coloring of right branch vertices is always possible. The residual projects onto precisely the available right branch colors at a sampled vertex. In particular, for any color other than \(1\), it tests the two designated pair colors. If two words give different marks at a vertex, choose a distinguishing nonbaseline color for that vertex and color every other right vertex zero. This test passes exactly one of the two residuals. Baseline occurrences from other left-assigned pairs, including pairs with both endpoints on the right, never create an extra nonbaseline mark.

Each case gives \(q^m\) distinct residuals. Assigning a cover label and a color permutation to each residual gives an injection into a set of size \(kq!\). For a cut with exactly \(m\) left vertices and all pair colors right-assigned, the cover count equals the number of color orbits of \(m\)-symbol words. For fixed \(q\) and growing \(m\) that count is asymptotic to \(q^m/q!\), because all nonidentity permutations fix at most \((q-2)^m\) words. The new bound gives the optimal leading asymptotic even when the pair masks vary with the partition node. The width model constrains residual composition up to color renaming. A circuit lower bound would also require a reduction from the circuit model to these residual covers.

[Checked fixed-cut and additive-mask theorems](OrderedPairTernaryFloor.lean)
