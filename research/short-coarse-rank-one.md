# Parametric rank-one certificates for a bounded window of full coarse blocks

Fix an ordered chain of constant width, a constant \(d\), and a constant \(K\) of consecutive aligned blocks. Block \(j\) has a binary address \(u\) ranging over its full \(b_j\)-bit cube in numerical order. Given Boolean outer variables \(a\), its alphabet is the profile \(D_j(a)+L_j(u)\) of \(d\) bits and the scalar bit
\[
 q_j(a,u)=Q_j(u)+C_j(a)\cdot u+c_j(a),
\]
where \(L_j,D_j,C_j\) are affine, \(Q_j\) is fixed quadratic, and \(c_j\) is quadratic. Each symbol supplies a specified nondecreasing map. For each profile and block, if either scalar alternative has rank at least four, require its opposite to have rank at most two. The alphabet tables are supplied or evaluated in polynomial time.

For fixed distinct input points \(p_0<p_1\), there is a polynomial list of branches expressing that the whole window merges the pair. Each branch has affine equations and constantly many quadratic equations, in \(a\) and existential address variables of polynomial total length. A fixed \(a\) merges the pair exactly when it extends to a solution of some branch. For every candidate distinct output pair there is also a transport list of the same form. Such a transport gives the exact output conditional on survival, and each actual surviving pair has a transport with its true output. Thus existential rank one on three specified track points, or existential rank loss on them, is deterministic polynomial time. The lengths \(2^{b_j}\) are binary and the mixed coefficient ranks are unrestricted.

The outer parameters may include a common high block index with binary bounds, and additional affine and constantly many quadratic equations. A fixed number of flag tests can be imposed by equations for a true affine flag or a chosen violated row for a false flag. Polynomially many outer carry or row branches are allowed.

## Composition of pair certificates

A merge certificate is sound if its equations imply equal outputs, and complete if every merger admits a certificate. A transport for candidate distinct output \(y_0<y_1\) is sound if, on a solution of its equations, the true output is that pair whenever the input survives. It is complete if every surviving pair admits a transport with its true output.

For a constant list of subintervals, certify a merger by choosing a subinterval with a merge certificate and transports through all preceding ones. If the true pair already merged earlier, it remains equal. Otherwise induction through the transports gives the true input to the claimed merge. Conversely choose true transports up to the first merger. To transport through the whole word, compose transports. At each join the guessed pair is from a finite chain of constant width. The empty word has the identity transport and no merger. Keep existential variables of different certificates separate, aside from their common clock or boundary variables.

## Rank-three symbolic pieces

Suppose all realized symbols in a full cube have rank exactly three. Read each symbol's three image points in increasing order. The map from the preceding image ordinals to the next image ordinals is the bridge. Its only full-rank possibility is identity. Every rank-two bridge takes any surviving pair onto its whole image. Thus there are four merger certificates:

1. The first symbol merges the input pair.
2. A rank-one bridge occurs.
3. The first nonidentity bridge merges the two ordinals after the first symbol.
4. Two consecutive nonidentity bridges have rank two and the latter merges the full image of the former.

These are sound even if the pair already merged. For completeness inspect the first merger and, when it is a rank-two bridge, its preceding nonidentity bridge, if any. A transport guesses the first and final symbol labels and either certifies no nonidentity bridges or guesses the last rank-two bridge and certifies no later nonidentity bridge. In the first branch keep the initial ordinals, and in the second use the full image of the last bridge. Decode at the final raw symbol.

For a local adjacent pair choose its binary carry at coordinate \(i\). Its two addresses share the free coordinates \(v\) and differ on fixed bits. Fixing the two profiles adds at most \(d\) affine rows in \(v\), since their linear parts agree. The scalar difference adds at most one affine row in \(v\), because the mixed terms of \(a\) cancel on a fixed flip of address bits. One scalar sample supplies one quadratic equation.

For fixed outer parameters and the resulting affine fibre in \(v\), a first or last feasible \(v\) has at most two exceptional free bits, relative to all zeros or all ones respectively. Use lowest-pivot elimination so free-bit order is actual numerical order. For a first point, restrict its zero free variables to zero. A nonzero polynomial of degree at most two has a nonzero value at a subset of those remaining coordinates of cardinality at most two. If the minimum had more than two ones among the free variables, this would give an earlier solution. Complement the variables for the last-point version. Add the affine pivot bits and carry bit. The first event's receiver has at most \(d+4\) ones. The last event's source has at most \(d+4\) zeros.

Test the first and last event by guessing such a sparse receiver or source and its endpoint labels. Absence of other events in the prefix strictly before the receiver, or suffix strictly after the source, gives only boundedly many aligned cubes and seams. For events with sources \(s<t\) at bounded distance, enumerate the distance and directly test the constant shifts. Otherwise choose a dyadic \(D\) with \(2D\le t-s-1<4D\). Keep the high index of the left bin symbolic, choose the bounded displacements of the needed bins, and partition the carries of their shifts. The source \(s\) is the last event source in its bin. The receiver \(t+1\) is the first event receiver in its bin. An event crossing a seam has one extreme low address immediately. The sparse bounds give polynomial lists of literal low bit strings for both ends. The slot interval \([s+1,t+1)\) contains exactly the pairs with sources strictly between \(s\) and \(t\). Its two dyadic edge covers and full interior bins have boundedly many pieces. Enforce the legal binary horizon on the actual endpoint pairs.

For each full piece use the [parametric motif-avoidance branch list](parametric-long-motif-avoidance.md) with forbidden adjacent-label pairs. At seams guess the two exact labels and require that they are allowed. The constant number of independently chosen branches adds only a constant number of quadratic equations. This is the [rank-three certificate of the opposite-low proof](opposite-low-rank-alternative.md) with outer parameters retained. In the two-event test the two endpoint addresses keep their common high bin index through the gap checks.

## Mark-free symbolic pieces

Call a letter of rank at most two a mark. For a full cube required to be mark free, enumerate its profile offset \(D(a)\). Its attained profiles are then fixed. If none has a marked alternative, all alternatives on these profiles have rank three by the rank promise. Apply the preceding rank-three certificates. This branch is mark free by construction.

Otherwise pick an attained profile with a marked alternative. If both alternatives are marked, the branch is impossible. Mark-freeness fixes the scalar to the unmarked bit over that profile's whole affine fibre. In affine coordinates on the fibre, the fixed polar form must vanish and all linear coefficients become affine constraints on the mixed slope. The fibre has codimension at most \(d\), so the full lower polar rank is at most \(2d\), and the mixed slope has at most \(2^d\) extensions from its required restriction. Enumerate these extensions and the scalar value at the cube origin, conditioning the outer variables by affine equations and one quadratic equation. Each branch fixes the complete lower clock. Verify mark freedom, then compute its exact table. A quadratic of polar rank at most \(2d\) is a quadratic in \(2d\) fixed linear forms plus an affine term. Together with the original profile this is a constant number of affine bits. Compose the lower and upper children of each dyadic block, identifying equal subproblems by the level and the offset of those affine forms. This computes the exact product in polynomial time. Checking mark freedom also uses the resulting constant-profile description or directly tests every marked label by affine elimination and one quadratic condition.

For a mark-free interval with boundedly many full cubes, conjoin the mark-free branch equations and compose the certificates from its pieces. When only mark freedom is required, omit their pair calculations.

## First and last marks, and a gap between marks

A unary mark type fixes an affine profile and the scalar label. Its first occurrence in a full cube has at most \(d+2\) ones, and its last has at most \(d+2\) zeros, by the same affine-fibre argument without a carry. To guess the first mark among all types, guess its sparse address and label, and require the prefix before it to be mark free. This prefix has at most \(d+2\) aligned pieces. The last mark uses the suffix after its address. Empty edge fragments impose no conditions.

For consecutive marks \(s<t\), test bounded \(t-s\) by constant shifts of a common symbolic address. Otherwise choose a dyadic \(D\) with \(2D\le t-s-1<4D\). Their bins have bounded displacement. The first mark is last in its bin and the second is first in its bin, so their endpoint offsets are sparse in the relevant directions. Their open gap consists of two edge covers and boundedly many full bins. Guess both endpoint labels and certify all pieces in the gap mark free. Sparsity is applied after fixing the actual outer variables and endpoint labels, but the candidate offsets are literal bit strings independent of them. Thus the algorithm keeps the outer variables free rather than eliminating them in intermediate tests.

## A full arbitrary block

A pair merges in a full block if and only if at least one of the following cases applies.

1. A rank-one mark occurs.
2. Consecutive rank-two marks occur, and the second merges the first's full two-point image after their intervening gap. Certify a merger of that image pair in the mark-free gap, or transport it and require the second mark to merge the declared output.
3. There is a first rank-two mark, and the supplied pair merges in its mark-free prefix or at that mark. For merger at the mark, transport through the prefix and apply the mark to the declared pair.
4. There is a last rank-two mark, and its full image pair merges in the mark-free suffix.
5. The whole block is mark free and has a merge certificate for the supplied pair.

These cases are sound. After a rank-two mark distinct points necessarily give its whole image, and earlier mergers persist. They are complete by inspecting the first merger. A rank-one mark anywhere gives case 1. In its absence the merger is before or at the first rank-two mark, between successive marks with the later endpoint included, after the last mark, or in a block with no marks.

For a transport on the whole block, either certify that the block is mark free and transport there, or choose the last rank-two mark, certify the suffix mark free, and transport the mark's full image through that suffix. A surviving pair does not pass a rank-one mark, so these alternatives cover every survivor. Testing earlier collisions is unnecessary for the conditional claim.

This proves the branch lists for one block and hence for their bounded composition. On three given ordered raw points \(x_0<x_1<x_2\), rank one is the conjunction of mergers of \((x_0,x_1)\) and \((x_1,x_2)\). Rank below three is their disjunction. For conjunction keep independent inner witness addresses and common outer clock variables. The product of the two polynomial list sizes is polynomial. Each branch has constantly many quadratic equations after affine elimination. Expand their indicators into \(2^k\) quadratic character sums for \(k\) equations. Evaluate each sum by reducing the polar form into two-variable symplectic blocks and evaluating the affine part on its radical. This decides the existence questions with no symbolic test for exact noncollision.

## Physical coarse blocks and high carries

If \(\mathcal U\) is the plateau carrier and its direction contains the lowest \(b\ge1\) plateau-index axes, a full aligned group of \(2^b\) plateaus has a constant flag. Pair the plateaus into aligned \(2R\)-packets, obtaining a full cube of \(2^{b-1}\) packet letters. Both flag bits of a packet are fixed in the group. By the symbolic plateau table its exact map uses a constant affine profile and one scalar quadratic bit. Artificial scalar complementation preserves the flags and affine profile. The paired central double gives the required opposite-low promise. Unrealizable affine profiles for the fixed flag can be filled with constant maps, since feasibility with that flag is affine or a union over its possible violated rows, and independent of the scalar.

For a window of a fixed number of coarse groups, let \(G\) be the symbolic high group index. For each required offset \(j\), carry-partition \(G+j\). A shift by a constant \(j\) can be decomposed into \(|j|\) increments or decrements. Each increment or decrement is partitioned by its carry or borrow coordinate. A fixed number of shifts therefore has polynomially many simultaneous cases. On a case the shifted addresses are the same free high coordinates with fixed bits prescribed. This preserves degree two of high scalars and affineness of the profiles and mixed slopes, and gives a common outer parameter for every group. The bounded shifts of inner dyadic bin indices in a gap use the same partitioning while retaining their inner existential variables. Binary bounds can be enforced by aligned high cubes. Guess each group flag by its affine equations or a selected violated row. All these outer constraints are shared by the two pair-merger tests for rank one.

At a preceding ordinary checkpoint its three canonical raw points depend on a constant profile and scalar label at the corresponding preceding address. Enumerate that label and impose its equations before the merger tests. One given full strict ordinary plateau at a boundary can also be included by conditioning its constant-size label and applying its exact table. This proves the short coarse-window result for arbitrary \(b\ge1\) and a bounded number of coarse groups.

The verification is a textual proof using the fixed-profile symbolic motif and opposite-low lemmas.
