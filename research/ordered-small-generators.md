# Two and three generators for ordered cut readouts

An ordered graph has one total nondecreasing update at each binary-addressed transition. A cut includes every start, excludes every forbidden finish and propagates inclusion along every update. Below each input block preserves the trajectories of its two endpoints. Acceptance at the probe is forced by the low trajectory in the positive case. Rejection is forced by the suffix from the probed state to the forbidden high finish in the negative case.

## Three states and two nonidentity generators

Let \(Q(x,y)\) be an ordinary polynomial-time test and \(b(x,y)\) a Boolean label. The desired bit is the label of the lexicographically greatest qualifying \(y\), with default zero. On \(0<1<2\), use
\[
 f=(0,0,2),\qquad g=(1,2,2),
\]
and identity. Here a word of maps is written in chronological order. Then \(f\) writes zero to either low state, \(fg=(1,1,2)\) writes one to either low state, and \(gf=(0,2,2)\) sends state 1 to 2 while keeping both endpoints. All maps fix state 2.

Start in 0. In the first scan, process \(y\) in ascending order. Use identity when \(Q=0\) and otherwise use \(f\) or \(fg\) to write the given label. Query state 1 just after this scan. In the second scan, process the same \(y\)'s in descending order. At a qualifying \(y\), send 1 to 0 by \(f\) if the label is one, and to 2 by \(gf\) if the label is zero. The suffix maps fix 0 and 2, so the first qualifying slot settles the outcome. Finish with \(gf\) to send an unsettled probe to 2. In either case the complete block sends the actual trajectory from 0 to 0 and fixes 2. Take 2 as the forbidden finish.

For a deterministic polynomial-time machine with a SAT oracle, place its guessed answer transcript first in \(y\). Append certificates for its yes answers and a bit claiming its final output. Check the validity of every yes certificate and the claimed output under simulation with the proposed answers. The actual transcript has some qualifying certificate. A lexicographically greater transcript disagrees first at a false yes on the same issued query, so has no qualifying certificate. Thus the greatest qualifying \(y\) carries the actual machine output. This realizes every \(P^{\mathsf{NP}}\) language. To obtain constant-depth local updates, append gate values of the deterministic verifier to the existential word \(y\). Local wire equations and a conjunction test consistency and acceptance, and the label is the claimed output bit. Appended values come after the answer transcript and preserve its priority. [Krentel, *The Complexity of Optimization Problems*](https://doi.org/10.1016/0022-0000%2888%2990039-6)

## Four states and three nonidentity generators

Suppose qualification means \(\forall z\,R(x,y,z)\). Each \(y\) has a label \(b(x,y)\). Set
\[
 f=(0,0,2,3),\qquad g=(0,1,1,3),\qquad h=(1,2,3,3).
\]
The generators \(f,g\) are idempotent and all three fix 3. Composing the following words gives the indicated maps on \(0<1<2<3\).

| Map | Outputs | Word |
| --- | --- | --- |
| \(C\) | \((0,0,2,3)\) | \(f\) |
| \(K\) | \((0,1,1,3)\) | \(g\) |
| \(A\) | \((1,1,2,3)\) | \(fgh\) |
| \(D\) | \((0,2,2,3)\) | \(ghf\) |
| \(E_1\) | \((0,0,1,3)\) | \(fg\) |
| \(E_0\) | \((0,1,3,3)\) | \(hfg\) |
| \(Z\) | \((0,3,3,3)\) | \(hfhf\) |

The prefix scans \(y\) in ascending order and stores its current Boolean value at 0 or 2. At a label-zero row, apply \(K\) to move the memory pair to \((0,1)\), apply \(D\) at each counterexample \(z\), then apply \(C\). No counterexample gives \((0,0)\), while one or more counterexamples give \((0,2)\). At a label-one row, first apply \(A\) to move the memory pair to \((1,2)\), apply \(C\) at each counterexample, then apply \(D\). No counterexample gives \((2,2)\), while at least one gives \((0,2)\). Each qualifying row therefore writes its own label, and each other row preserves the old one. Start with 0 and apply \(K\) at the end of the prefix. The low trajectory is now at 0 or at the probe 1.

The suffix scans \(y\) in descending order. At row boundaries its unsettled state is 1, and 0 and 3 remain fixed by all complete rows. At a label-one row, leave this state at 1 initially, apply \(D\) on counterexamples, then \(E_1\). With no counterexample this sends 1 to 0. Otherwise it sends 2 back to 1. At a label-zero row first apply \(D\), then apply \(K\) on counterexamples, then \(E_0\). Without a counterexample this sends 2 to 3, and otherwise it sends 1 back to 1. Apply \(Z\) at the end to handle the case where no row qualifies. As a result, the probed state reaches 0 when the greatest qualifying row has label one and reaches 3 otherwise. The actual low trajectory ends at 0 in every case. The state 3 is fixed all along, so the blocks can be concatenated with 3 as the forbidden finish.

To simulate a deterministic polynomial-time machine with a \(\Sigma_2^{\mathsf P}\) oracle, use the same guessed transcript protocol. Each yes oracle answer now has an existential witness \(u\) certified by a check \(\forall v\,R_{\mathrm{oracle}}(q,u,v)\). Put the \(u\)'s and the claimed output after the transcript in \(y\). A single universal vector \(z\) covers the universal checks of all the claimed yes answers. The lexicographic argument still gives the true transcript. This realizes all \(P^{\Sigma_2^{\mathsf P}}\) languages. Any deterministic polynomial-time predicate for the inner check can be made constant-depth by giving a universally quantified vector of all its circuit gate values. If the vector fails local consistency the check is vacuously true. Otherwise require its output to be one. The unique consistent vector proves equivalence. The output label is again the explicit claimed output bit in \(y\), checked as part of the inner predicate.

## Addressing, and a limit on the original two-generator alphabet

Use one binary-addressed block for each \(x\) of the same length. For the three-state case use \(2^{|y|+2}\) transitions per half-block, with two edges per witness slot and reserve the upper half of the suffix for the default \(gf\). For the four-state case each row occupies \(2^{|z|+4}\) edges, with four phases and four edges per slot. The prefix phases implement initialization, scan, fold and padding. Use the padding of the last row to apply \(K\) just before the probe. In the suffix padding of the last row apply \(Z\). A block has two halves of \(2^{|y|+|z|+4}\) transitions. All irrelevant edges are identity. Descending row order is obtained by complementing the bits of the ascending row counter. The phase tests and choosing the macro-letter are constant-depth and polynomial-size. The probe address keeps \(x\) as a field and fixes the rest of its index and state bits.

A two-generator alphabet cannot generate all the displayed four-state macros. Every nonidentity map on four states has rank at most three. A rank-three product has the same image as its last nonidentity generator. The macros use three different images of rank three, namely \(013,023,123\). This is a restriction on the macros themselves.

For ordered four-state graphs with start 0 and forbidden finish 3, suppose the trajectories from 0 and 3 end at a safe state and at 3, respectively. For any two-generator alphabet in which one generator has rank at most two, these tracks can be recovered in \(P^{\mathsf{NP}}\). Their distinctness follows from their distinct terminal states. A rank-one letter cannot occur. The latest rank-two letter of this type in the prefix, if present, resets the pair to its image. Find it by binary search using NP existence queries on intervals. Only repetitions of one remaining nonidentity generator follow it. Find their number truncated at four using the same queries, and apply the corresponding power to the pair. Starting from 0 and 3 handles a prefix without the reset letter. The indexed cut consisting of the states up to the forward low trajectory is coherent by monotonicity and excludes 3. This applies in particular to the earlier alphabet \(0002,1233\). It gives a necessary condition for stronger forced-readout bounds by changing only the macros over those two generators.

## Two rank-three generators

Keep the same endpoint promise. Write \(S_\alpha\) for the three-element image of a nonidentity letter \(\alpha\). A consecutive pair of nonidentity letters \(\alpha\beta\) has rank three exactly when \(\beta\) is injective on \(S_\alpha\). In that case its action from \(S_\alpha\) to \(S_\beta\) preserves their three ordinal ranks. Otherwise the pair has rank two and resets the two surviving trajectories to its image.

If a mixed pair \(\alpha\beta\) has rank two, the last occurrence of that adjacent pair in a prefix can be computed in \(P^{\mathsf{NP}}\), ignoring identities. Find the maximum index carrying \(\alpha\) which has some later index carrying \(\beta\). The first \(\beta\) after that index is the end of the last such pair. Both searches use existential index queries. After this reset the remaining nonidentity letters have the form \(\beta^i\alpha^j\). The truncated counts suffice. If no such pair occurs the same expression describes the whole prefix. Therefore the downward cut at the forward track lies in \(P^{\mathsf{NP}}\).

If both mixed pairs have rank three, define \(\eta_\alpha\) to be the map on ranks \(0,1,2\) induced by \(\alpha:S_\alpha\to S_\alpha\). A common \(b\in\{0,1\}\) with \(\eta_\alpha(b)\le b\) for both letters yields a coherent cut. With some nonidentity letter already read, include precisely the first \(b+1\) elements of the last letter's image. An identity stays in that image, a mixed step preserves ranks, and a same-letter step respects the stated inequality. At the first nonidentity step the start 0 goes to rank 0. The finish excludes rank 2 of the last image, which is 3 by the endpoint promise. Prefixes with no letters use the singleton start label.

Only the two unordered pairs \(\{0012,1233\}\) and \(\{0013,1233\}\) evade these criteria. Indeed, among rank-three maps the only ones with \(\eta_\alpha(0)>0\) are \(1223\) and \(1233\). Each has image \(123\). Its partner must collapse input 0 with input 1 to be injective on \(123\). For \(1223\) the partner image must omit 1 or 2, hence the partner is \(0023\) or \(0013\), and all have \(\eta_\alpha(1)\le1\). For \(1233\) the partner image must omit 2 or 3, hence the partner is \(0013\) or \(0012\). Thus on the stated endpoints the original rank restriction separates all remaining two-generator cases into elementary \(P^{\mathsf{NP}}\) cuts or these two exceptional cases.

### Local obstruction in the exceptional cases

Consider a macro that begins with an anchored triple \(S_\alpha\). Each step's letter may depend on at most \(r\) entries from a freely specified vector \(v\in\{0,1\}^m\) of candidate counterexamples. The selected coordinates at each step are fixed in advance. Coordinates can be queried repeatedly, and the macro can have any fixed finite length. If both same-letter adjacencies lose rank and both mixed adjacencies retain it, such a macro cannot preserve rank three on the anchored triple for every \(v\ne0\) and lose rank for \(v=0\) when \(m>2r\).

In fact, with \(\alpha\) as the initial anchor, any rank-preserving prefix has an alternating sequence of nonidentity letters beginning with \(\beta\). Let \(D_t\) be the number of \(\beta\)'s minus the number of \(\alpha\)'s at prefix length \(t\). The alternating condition gives \(D_t\in\{0,1\}\). Each letter indicator is a real multilinear polynomial of degree at most \(r\), so \(D_t\) has degree at most \(r\). At the first rank drop for \(v=0\), the repeated letter gives \(D_t(0)=-1\) or \(D_t(0)=2\). Then \(D_t(D_t-1)\), multilinearized on the Boolean cube, has degree at most \(2r\) and is nonzero exactly at \(0\). The unique multilinear polynomial for a nonzero function supported at \(0\) is a scalar multiple of \(\prod_i(1-v_i)\), of degree \(m\). This proves the obstruction for raw local guards of bounded locality. The ambient model can use guards that see more of the represented verifier.

Lean verifies the generator orders, the exact macro table and both one-block trajectory identities for arbitrary lists of qualified rows. The addressing, oracle reductions and two-generator limitations are proved in the text. [Lean finite verification](OrderedSmallGenerators.lean)
