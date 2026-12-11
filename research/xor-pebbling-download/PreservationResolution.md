# Resolution lower bounds for a parity-preservation certificate

There are two-bit XOR pyramids with $N$ vertices and $O(N)$ retained clauses of width three whose entire parity cube survives the first download of $A=a_0\lor a_1$. A fixed first-bit word lifts every old parity, and single-parity raw counts are polynomial-time computable both before and after the download. The direct 3-CNF for the existence of a lost parity has minimum resolution width and clause space $\Theta(N)$, and shortest refutation length $2^{\Theta(N)}$. This CNF uses only actual parity query coordinates.

## The direct loss CNF

Use the [two-switch construction](FullOldImage.md) for intervals on an ordered sequence of gaps. A lost parity has $p_a=0$, so fix that coordinate. The parity bits $p,q$ of the two switches for a pair select its intervals via $p\land\neg q$ and $\neg p\land q$, respectively. At each gap require the disjunction of the selection terms of all intervals containing it. On the family below at most three intervals contain any gap, so distribution gives at most eight clauses of width at most three per gap. All other query coordinates can be filled arbitrarily. This 3-CNF is satisfiable exactly when some parity is lost.

## From a 3-CNF to ordered intervals

Let $F$ be a 3-CNF. Give each literal occurrence its own variable copy with the original sign. For the copies $u_1,\ldots,u_j$ of one variable, enforce equality by a directed cycle with fresh relays,

$$
u_1\to v_1\to u_2\to v_2\to\cdots\to u_j\to v_j\to u_1.
$$

Treat each implication as a binary clause. Reserve the incoming implication of each positive copy and the outgoing implication of each negative copy. These reserved clauses are distinct because no edge has two copies as endpoints. A variable with one copy also has two distinct implications.

Replace each ternary clause by the chain

$$
 (L'_1\lor z_1),\qquad(\neg z_1\lor L'_2\lor z_2),\qquad
 (\neg z_2\lor L'_3),
$$

where $L'_i$ are the copied literals and $z_1,z_2$ are fresh. For a binary clause use $L'_1\lor z_1,\ \neg z_1\lor L'_2$. For a unit keep its copy. Immediately before each chain clause put the reserved implication of its copied literal. Append the unreserved implications. An input empty clause is a gap with no interval.

In this ordered 3-CNF $F'$, the sign used by an original occurrence appears in two consecutive clauses and its opposite sign appears once. Each sign of each relay or chain variable appears once. Thus each literal has an interval of occurrences, the two signs of each variable have disjoint intervals, and there are at most three covering intervals per gap. A parity bit occurs in at most twelve direct loss clauses, since at most three gaps use its pair and each contributes at most four occurrences. The equality cycles and OR chains give equisatisfiability.

Set the switch parity bits for a variable $u$ of $F'$ to $u,\neg u$, swapping signs if its negative interval comes first. Every distributed loss clause then becomes the clause of $F'$ at its gap. Next identify all copies and relays of each original variable. For a ternary clause substitute $z_1=\neg L_1$ and $z_2=L_3$. The first and last chain clauses become tautologies, and the middle one becomes the original clause. For a binary clause use $z_1=L_2$, and for a unit no further substitution is needed. Every clause of the direct loss CNF therefore maps to a tautology or an axiom of $F$ by a single signed-literal substitution.

## Resolution under the substitution

Maintain a derivable subclause of each nontautological image line. An image axiom is either skipped as tautological or is an axiom of $F$. For a resolution step let $P,Q$ be the images of the nonpivot parts of its parents, and $u,\neg u$ the images of their pivot literals. The conclusion has image $P\cup Q$. Skip it if tautological. If one parent image is tautological, its nonpivot part must contain the complementary pivot. For example if $P\lor u$ is tautological and $P\cup Q$ is nontautological, then $\neg u\in P$. The other parent image $Q\lor\neg u$ is contained in the conclusion, so reuse its subclause. If both parents are nontautological, use the two existing subclauses. When a pivot sign is absent, reuse that pivot-free subclause. When both survive, resolve on the image pivot. This derives a subclause of the conclusion with no widening and at most one new line. The empty conclusion forces the empty subclause. Thus every refutation projects to one of $F$ with no increase in width or length.

## Linear-size pyramids

For $M$ gaps and $K$ variable pairs, put $b=\lceil\sqrt{\max(M+1,2K,1)}\rceil$. Place stage origins in the $b$-by-$b$ rectangle with rows $0,\ldots,b-1$ and columns $3b+2,\ldots,4b+1$. Put switch origins in the rectangle with rows $5b,\ldots,6b-1$ and columns $b+2,\ldots,2b+1$, and take height $H=8b+4$. Each stage origin reaches every switch by an exterior left-or-stay path. The minimum row difference is $4b+1$ and the maximum required left shift is $3b-1$. Every origin has row plus column at most $8b$, so it reaches both exterior endpoints in row $H-2$. Internal exterior origins have derived ordinary parity premises. The first signed-transport step starts by using these premises, as at an exterior source. For each required unguarded clause and each signed payload in the shared sink compiler use one such path. There are $O(M+K+1)$ paths of length $O(b)$, so the width-six preparation has $O((M+K+1)^{3/2})$ steps and omits $A$. The pyramid has $N=\Theta(M+K+1)$ vertices.

Take $F$ to be a Tseitin contradiction with odd charge on a family of edge expanders of maximum degree three. For an explicit choice, on $\mathbb F_p$ take the cycle with edges between successive residues and the matching between nonzero residues and their inverses. Discard loops and merge any duplicate edges. Loops contribute nothing to cuts and merging loses at most a factor of two in expansion. Put charge one at vertex zero and charge zero elsewhere. [Trevisan, expander constructions](https://theory.stanford.edu/~trevisan/cs359g/lecture16.pdf)

With $m$ edge variables, $F$ has $O(m)$ clauses, minimum refutation width $\Omega(m)$, and minimum resolution length $2^{\Omega(m)}$. The compiled pyramid has $N=\Theta(m)$ vertices, and its direct loss CNF has $O(N)$ variables and $O(N)$ clauses. The explicit indexed descriptions use $O(N\log N)$ bits. Equisatisfiability rules out an interval cover, so the full parity image survives. Literal projection transfers both lower bounds directly to the loss CNF. [Ben-Sasson and Wigderson, Corollary 3.6 and Theorem 4.4](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf#page=8)

For a 3-CNF the minimum clause space is at least the minimum width minus three, giving linear clause space on this family. Matching upper bounds follow from the assignment tree. At each leaf keep a falsified axiom. At each branch resolve the child clauses on the queried variable or reuse a child clause when its pivot is absent. The result is a subclause of the clause blocking the corresponding partial assignment. A depth-first traversal retains at most one intermediate conclusion per level, using $O(N)$ clause space. The proof has $2^{O(N)}$ lines and width $O(N)$. [Atserias and Dalmau](https://doi.org/10.1016/j.jcss.2007.06.025)

## Lean verification

[ResolutionLiteralProjection.lean](ResolutionLiteralProjection.lean) checks that signed-literal projection preserves ordinary refutations with no increase in width or length, including noninjective maps and the removal of tautological lines. [PyramidPacking.lean](PyramidPacking.lean) checks the packed origins, the exterior paths and the final exterior endpoints. The clause ordering and transfer from the Tseitin lower bounds are given in the text.
