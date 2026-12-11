# Polynomial-time endpoints for ordered cubic words with bounded-width blocks

Fix an odd prime \(p\) and a positive integer \(k\). The state is an \(s\)-bit word in numerical order. Time has an \(n\)-bit raw binary address. Each output bit of a letter is given by an explicit polynomial of joint degree at most three in state and time over \(\mathbb F_p\). At every legal time the letter is Boolean and nondecreasing on the whole state chain. The state bits have a common partition into consecutive blocks of at most \(k\) bits. At each block boundary the output prefix is a function of the raw input prefix through that boundary, for every legal time.

Given an interval of legal clock addresses and a starting state, the exact product endpoint is computable in deterministic time polynomial in the decoder length and \(s+n\), for fixed \(p,k\). Blocks may have unequal widths. Letter fibres and product rank are unrestricted. The full state chain and the word can both be exponentially large. The result also holds over fixed finite extensions of \(\mathbb F_p\).

On safe instances this gives a uniform polynomial-time evaluator for a coherent cut with any terminal taboo predicate given by a Boolean circuit. The label is the complement of the taboo test at the exact suffix endpoint. This endpoint is constant along each edge, and safety implies that all allowed starts have label one. Fixing the decoder and taboo circuit gives a polynomial-size Boolean circuit on the layer and state query bits, constructible in polynomial time. The endpoint algorithm also tests full product rank one by comparing the two extreme starts.

## Local tables and prefix fibres

Work on one aligned binary subcube of the clock interval. Fix its leading clock bits and reduce the polynomials to squarefree form. The unique coefficients are alternating sums of Boolean values, so over an extension field they lie in the prime subfield. An arbitrary interval uses \(O(n+1)\) such cubes in chronological order.

For a block \(j\) with \(M_j=2^{\mathrm{width}(j)}\) symbols, fix the clock \(t\) and the raw prefix \(u\) above \(j\). The block update is a nondecreasing table of \(M_j\) symbols. Call it active if it is nonconstant, and write \(A_j(t,u)\) for its Boolean activity. This is equivalent to its two end values differing.

For one fibre of the output prefix immediately above \(j\), the tables of all raw prefixes in that fibre occur in order. The maximum of each table is at most the minimum of the next. An active minimum is strictly below its maximum, so the active minima are distinct and strictly below the largest symbol. At most \(M_j-1\) raw prefixes in this fibre are active. [Lean capacity lemma](OrderedBlockActivity.lean)

Take a higher block boundary \(e\), a fibre of size \(F\) at \(e\), and \(\ell\) bits between \(e\) and the boundary above \(j\). If at least an \(\eta\) fraction of the raw extensions of every member of the fibre activate \(j\), then \(F\eta 2^\ell\) or more active extensions land in at most \(2^\ell\) output prefixes at the later boundary. The capacity lemma on each later fibre gives \(F\le (M_j-1)/\eta\). The count applies to an induced map beginning after any fixed raw prefix. Extending a capped prefix by a block multiplies its fibre cap by at most that block's alphabet size.

For each output coordinate of \(j\), let \(\Delta_{j,i}\) be its value on the last local input minus its value on the first. Its degree is at most two in clock and higher raw bits, since terms independent of the current block cancel. On the Boolean cube,
\[
 A_j=1-\prod_{i\in j}(1-\Delta_{j,i}^2),
 \qquad \deg A_j\le 4k .
\]
Each factor tests equality of two Boolean values.

## A bounded-fibre upper prefix

Number raw bits from the most significant end. Among mixed spatial terms \(x_vx_w\), \(v<w\), in all endpoint differences, choose the greatest first index \(h=v\). If none occurs, leave the upper prefix empty. Otherwise use a witnessing difference. The coefficient of \(x_hx_w\) survives every fixing of the clock and the other raw bits. Its two-bit table is nonzero at least once for each fixing. Apply the extension count with \(\eta=1/4\) at the boundary before the block containing \(h\). The prefix through the end of that block has fibre cap \(4(2^k-1)2^k\). Denote that boundary by \(H\). The [bounded-fibre band extraction](odd-field-radix-bands.md) applies to this prefix.

Fix a high context \((t,x_{\le H})\). Below \(H\) all endpoint differences are affine in the remaining raw bits. Scan them within a block in decreasing output significance. The first nonzero difference of ordered endpoints is \(+1\). Hence the first difference is Boolean. On its zero set the second one is Boolean, and so on. Over an odd field an affine Boolean function is a constant or one literal. Two nonzero coefficients would give at least three values on a two-dimensional Boolean face. The zero set of a nonconstant literal fixes one bit. Iterating on the residual subcube shows that every \(A_j\) is constant or an OR of at most \(k\) literals of distinct raw bits in this context.

Call a bit below \(H\) relevant in the fixed high context if toggling it alone can change an activity test on the remaining raw cube. Let \(b\) be the block containing the deepest relevant bit, or the boundary \(H\) when none exists. If \(b\) exists, a later activity test has a literal on that deepest bit. The literal's true value makes its table active for at least half the extensions of every prefix immediately above \(b\). Thus the intervening prefix after \(H\) and before \(b\) has fibre cap \(2(2^k-1)\).

## Only constantly many bits can affect activity

At a fixed high context the capped prefix before \(b\) has constantly many short exceptional blocks and arithmetic bands, at boundaries of the supplied blocks. On a band of \(L\) bits, fixing the higher raw prefix gives
\[
X\longmapsto \left\lfloor\frac{X+r\,2^L}{c}\right\rfloor,\qquad 0\le r<c .
\]
The bounded divisor has odd part one or three. The odd part three is allowed only at \(p=3\).

At a supplied block in the band with \(d\) bits and incoming remainder \(r'\), activity means that
\[
\left\lfloor\frac{r'2^d+2^d-1}{c}\right\rfloor>
\left\lfloor\frac{r'2^d}{c}\right\rfloor .
\]
For \(c=2^\alpha\) this is equivalent to \(d>\alpha\). For \(c=3\cdot2^\alpha\) it is false at \(d\le\alpha\), true at \(d\ge\alpha+2\), and equivalent to \(r'\equiv1\pmod 3\) at \(d=\alpha+1\).

If \(q\) raw band bits precede a block in this last case, the entering residue is a constant plus those \(q\) bits with weights \(1\) or \(-1\) modulo three. For \(q\ge2\) the residue test depends on each bit. Fix the bit to toggle and vary one other bit. The two attainable initial residues meet the two residues where the toggle changes the test. Thus \(q>k\) is impossible, since restricting an OR of at most \(k\) literals by fixing the raw prefix above the band leaves at most \(k\) relevant bits. Keep the first at most \(2k\) bits at whole-block boundaries as exceptions. In the rest of the band, for each width the activity tests are one common function of the raw prefix above the band, determined by its divisor. All exceptional blocks add only a bounded number of functions, each reading at most \(k\) relevant bits. The block \(b\) adds at most one such function.

Below \(b\), the activity tests are independent of raw bits below \(b\) at the current high context. Among blocks of one fixed width the tests are pointwise nonincreasing. Fix the raw prefix through \(b\). An inactive block of alphabet size \(M\) creates a fibre of size at least \(M\) immediately after it. A fibre at least that large exists at any later boundary, by averaging over extensions. A later everywhere-active block of the same width would give fibre cap \(M-1\) above it. Thus strict containment in this chain strictly changes the support density. Since the ORs of at most \(k\) literals have densities in \(\{0,1,1-2^{-1},\ldots,1-2^{-k}\}\), only a bounded number of functions occur here, including when \(b=H\).

Consequently only constantly many bits are relevant at any high context. For any bit relevant somewhere, fix a block and two lower assignments differing in that bit that witness its relevance at some high context. Their evaluations of \(A_j\) differ by a nonzero polynomial in the high variables of degree at most \(4k\). A nonzero squarefree polynomial of degree at most \(D\) is nonzero on at least a \(2^{-D}\) fraction of the Boolean cube. Fixing the variables outside an inclusion-maximal monomial preserves its coefficient, giving a nonzero evaluation for at least one assignment to its variables. Each candidate bit is consequently relevant on a constant fraction of contexts. Averaging gives a global constant bound. The candidates are precisely the lower raw variables occurring in some squarefree \(A_j\), found by coefficient comparison.

## A fixed state partition

Isolate the supplied blocks containing candidate bits. In each intervening gap the activity of each block reads only the high context and candidate bits above the gap. For a fixed raw prefix at the beginning of a gap, an inactive block of alphabet size \(M\) creates a fibre of size at least \(M\). The same extension argument forbids a later everywhere-active block of the same width within this gap. Thus the activity functions within each gap are pointwise nested in each width class, even on high contexts whose deepest relevant bit lies farther down.

Successive differences in each chain are disjoint Boolean functions of degree at most \(4k\). Every nonzero difference has support density at least \(2^{-4k}\), so there are only constantly many strict drops. Consequently only constantly many distinct activity polynomials occur in the whole tail. Compute their representatives by coefficient comparison and record the last occurrence of each.

Keep the recorded last-occurrence blocks as additional isolated blocks. Let \(S\) be the global candidate set and \(C\) one of the remaining contiguous gaps. Fix its higher raw prefix and the clock. Ask whether any of the recorded last occurrences below \(C\) can be active for some assignment to the still unknown bits of \(S\). There is no candidate bit inside \(C\). The test enumerates a constant number of assignments, using the already fixed values for candidate bits above \(C\). Each representative can be evaluated with the remaining irrelevant raw bits set to zero.

If the answer is yes, take an activating representative with last occurrence \(j\). Every raw word through the end of \(C\) has at least a \(2^{-|S|}\) fraction of activating extensions up to the boundary above \(j\). The extension count caps the fibres of the whole induced map on \(C\) at \(2^{|S|}(2^k-1)\). If the answer is no, every block at or below the start of \(C\) is inactive for every extension of the fixed higher raw prefix. Its activity polynomial's last occurrence is no earlier than that block, and all recorded last occurrences in this part of the word lie below \(C\). Thus at this slot the entire remaining suffix is constant block by block in each block's own input.

The test depends only on the clock and the raw prefix above \(C\). It is a Boolean combination of constantly many original endpoint rows at prescribed assignments, hence has bounded degree. Apply [conditional band extraction](low-codimension-retaining-cubic.md#conditional-extraction-of-arithmetic-bands) to \(C\) on the yes domain. Multiply each diagnostic by the guard for this domain. The total bad-window probability on the domain is bounded by the fixed fibre cap. A nonzero diagnostic product has bounded degree and hence constant lower support density. This marks only constantly many rows and uses polynomial-time coefficient tests. On the yes domain the resulting parts of \(C\) are arithmetic bands or isolated supplied blocks. On the no domain every remaining block is strict, including when processing has reached a subcomponent within \(C\).

## The endpoint algorithm

Take clock observations of only the original rows needed for the activity representatives, band heads and isolated blocks, including the prefix through \(H\). Their number is bounded in terms of \(p,k\). For activity evaluate the original endpoint rows at the required pinned states. The observations therefore apply to degree-at-most-three Boolean rows even when the polynomial for activity has degree greater than three. [Constructive observations and affine dependence](odd-prime-ordered-word-products.md)

The affine observations give a polynomial-size concatenation grammar. At a given depth, two clock prefixes with the same observation offset generate the same ordered sequence of terminal observation vectors. Store a representative clock for each terminal and grammar lengths in binary. Within a capped prefix, the [compact radix algorithm](compact-radix-trajectories.md) annotates each slot with its true higher input. An arithmetic component uses a floor-map composition representation. After its first \(L\) nonidentity letters for an \(L\)-bit band, the intermediate image has at most two points, so annotation caches at most two versions of the subsequent word per grammar node. Isolated blocks use finite transition tables and a cache indexed by the starting symbol. Start by annotating the prefix through \(H\).

For a long tail component, mark the slots where its gap's test answers no. The mark reads only the annotated higher input and the terminal's clock observations. At each marked slot every currently unprocessed block is constant in its own raw symbol under every continuation of that higher input. At every slot agreement of two runs through a block boundary survives by closure. At a marked slot the runs additionally agree on the output of the next block, since its higher raw input agrees and its own symbol is immaterial. After \(w\) marked slots any two runs with the same higher trajectory therefore agree on the whole suffix, where \(w\) is the number of remaining supplied blocks. [Lean suffix forgetting](BlockSuffixForgetting.lean)

Find the last at most \(w\) marks by capped counts and rank selection in the grammar. If there are at least \(w\), discard the interval before the earliest selected mark and restart the unprocessed suffix in any state, preserving the requested endpoint by the agreement argument. Otherwise keep the supplied initial suffix. Split at the selected slots. On the intervening intervals the component is arithmetic, so annotate it and recurse on the lower components. At each marked slot evaluate the full decoder on the current state using the actual numerical address, recovered from the ordered grammar lengths, and pass the resulting state onward. The representative clock can determine the mark while giving different strict writes. Those writes are evaluated at their actual addresses.

Every call has at most \(w+1\) recursive intervals, the number of components is bounded, and each annotation, restriction and point update takes polynomial time. This proves the claimed uniform bound. The common block condition is itself verifiable from the decoder. At each possible boundary, test on the legal clock cubes by squarefree coefficient comparison whether any higher output row depends on a lower raw bit. Taking all closed boundaries gives the finest valid partition. The Boolean range can be checked by the identities \(F_i^2=F_i\). Numerical monotonicity is a separate promise.

## Examples, boundary and proof scope

The first inactive block cannot identify a reset for mixed widths. In the partition with one bit followed by a two-bit block, the ordered map \((x,u,v)\mapsto(0,x,u)\) has an inactive first block and an active second block at every higher prefix. The test above checks for activity in every remaining block before certifying a reset.

For a family with exponentially many complete letters and unbounded fibres, take a two-bit block \((x,y)\) followed by \(s\ge1\) singleton bits \(z_1,\ldots,z_s\). Use raw clock bits \((\tau,t_1,\ldots,t_s)\) and set \(z_0=0\). The top pair and suffix are
\[
(x',y')=(xy,x(1-y)),\qquad
z_j'=(1-x)t_j+x\big((1-\tau)z_j+\tau z_{j-1}\big).
\]
The pair table is \(00,00,01,10\) in numerical order. On the two merged top inputs the suffix is the same clock word \((t_1,\ldots,t_s)\). Within each other top input the suffix is an identity or a right shift. The letter is ordered and jointly cubic, with \(O(s)\) monomials. It has a fibre of size \(2^{s+1}\) and rank at least \(1+2^s\). The first output reads the second raw bit, and varying the \(t_j\) alone gives at least \(2^s\) distinct full letters. After three slots the product is constant: the top pair after two slots has \(x=0\), so the third writes its clock word to the whole suffix. With any terminal taboo test and safe starts, the algorithm evaluates one coherent cut without a table of the letters.

At quartic degree over \(\mathbb F_3\), a single three-bit block suffices for a \(\Delta_2^{\mathsf P}\)-complete endpoint problem, and a four-bit block suffices for an NP-hard forced cut label. The larger-width cubic compiler also gives hardness without a fixed block width. [Quartic endpoints](ternary-quartic-lex.md) · [Quartic forced cuts](ternary-quartic-forced-sat.md) · [Unbounded-width cubic compiler](wide-cubic-ordered-compiler.md)

Over larger odd fields the dyadic argument for bounded activity extends the result through joint degree \(p-1\). In particular, it covers quartic decoders over \(\mathbb F_5\). It also allows explicit bounded-variable output rows in every characteristic. [Bounded-activity extension](junta-block-trajectories.md)

Classical evaluation of a straight-line program over a fixed finite monoid computes one value per grammar node. Here the monoid of ordered transformations grows with the physical state chain. The proof constructs a grammar for the scheduling decisions and represents long prefix updates by floor maps. It treats full strict writes at their actual addresses. [Lohrey, *Word Problems and Membership Problems on Compressed Words*, §3](https://inf.informatik.uni-stuttgart.de/fmi/ti/personen/Lohrey/04-SIAM.pdf)

Lean checks the active-table capacity, the activity indicator identity, affine Boolean rigidity, finite ternary differences and suffix forgetting on heterogeneous block alphabets. The bounded number of activity positions, the conditional partitions and the endpoint algorithm are written proofs. The affine-dependence input uses Fu and Fu for characteristic three and Karam for larger odd primes, as detailed in the linked observation theorem.

## Exact rank remains a counting problem

For the interval product \(g\), the number of starting states \(x\) with either \(x=0\) or \(g(x-1)<g(x)\) is exactly \(|\operatorname{im}(g)|\). Guess \(s\) raw bits of \(x\) and use the endpoint algorithm on this adjacent pair. This makes exact rank a \(\#\mathsf P\) function even for an exponentially long binary-clock word. A threshold \(1\le K\le 2^s\) is in \(\mathsf{PP}\). One extra fair branch accepts on \(2^s-K+1\) out of \(2^s\) paths, so the combined machine has a strict majority precisely when the rank is at least \(K\).

The matching hardness holds at block width one. In fact, two explicit ordered quadratic retractions selected by one clock bit give a joint cubic word whose rank encodes a verifier's count. Its product is itself an explicit single cubic letter, so a one-slot cubic word is already \(\#\mathsf P\)-complete for exact rank under metric reductions and \(\mathsf{PP}\)-complete for thresholds under many-one reductions. [Reduction and finite rank identity](idempotent-triangular-rank.md#hardness-with-two-idempotent-letters)
