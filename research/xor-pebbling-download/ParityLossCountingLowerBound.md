# An ETH lower bound for counting paired-XOR images of raw 2-CNFs

For a raw 2-CNF $D$ on pairs $(x_{v,0},x_{v,1})$, count the vectors $(x_{v,0}\oplus x_{v,1})_v$ obtained from satisfying assignments. The graph has one vertex per pair and an edge whenever a clause uses two different pairs. Unless the Exponential Time Hypothesis fails, there is no $2^{o(w\log w)}N^{O(1)}$ algorithm for this exact unweighted count on inputs of size $N$ with a supplied tree decomposition of width $w$. The reduction uses one oracle query and raw clauses of width at most two.

## Source instances

Use Directed Feedback Arc Set on the instances in the proof of Theorem 2 of [Bonamy, Kowalik, Nederlof, Pilipczuk, Socała and Wrochna](https://arxiv.org/pdf/1707.01470). They reduce from the ETH-hard $k\times k$ Hitting Set with thin sets via permutation formulas. The permutation formula of Lemma 17 has $O(k)$ indices and each clause has at most $k$ disjuncts. In the proof of Lemma 18, a clause with $\ell$ disjuncts introduces $2\ell+2$ fresh indices, $2\ell$ clauses of length three and two unit clauses. Each clause has its own fresh indices. In the final reduction each length-three clause adds six private digraph vertices, and each unit adds an arc. Therefore these hard digraphs have a shared set $W$ of $O(k)$ vertices and bags $B_i=W\cup U_i$ with pairwise disjoint private sets $U_i$. Each private set has at most $14\ell+2=O(k)$ vertices for the corresponding clause. Every arc is in a bag. Put one central bag $W$ adjacent to the bags $B_i$. The total size is polynomial in the thin Hitting Set input. One may use one empty-private bag when there are no petals, so the number $m$ of bags $B_i$ is positive.

An arc deletion set leaves an acyclic graph exactly when there are total orders on the bags that agree on $W$ and respect every retained arc. One direction restricts a global topological order. For the other, interleave the private vertices of the different bags inside each successive gap of the common order of $W$, respecting their order within each bag. The same argument applies with $W=\varnothing$.

## Optional constraints and their weights

Use one primary pair for each digraph vertex and write $x_v$ for its first raw bit. Its second bit is unused. For each optional constraint introduce a fresh switch pair $(a,b)$ of parity $a\oplus b$, using the clauses in the following table. Boolean inequalities are binary implications. An even switch activates the constraint. An odd switch admits every primary assignment.

| Constraint | Raw clauses | An odd lift |
| --- | --- | --- |
| $L\to R$ | $L\le a,\ b\le R$ | $a=1,b=0$ |
| Unit $R$ | $a=1,\ b\le R$ | $a=1,b=0$ |
| $x_u=x_v$ | $a\le x_u,\ a\le x_v,\ x_u\le b,\ x_v\le b$ | $a=0,b=1$ |

Here $L,R$ can be signed primary literals. At even parity substitute $a=b$; in each row every primary assignment obeying the activated constraint then has a lift. Switches are independent once the primary assignment and their parities are specified.

For the moment assign indeterminate weights to individual phase choices. For every unordered pair $\{u,v\}\subseteq B_i$, put two switches for the opposite implications, each with active weight $z$ and inactive weight one, and one optional equality with active weight $y$ and inactive weight one. For every vertex of $B_i$, put a switch for each of the two unit signs, again with active weight $y$ and inactive weight one. Repeated uses in different bags get separate switches. For each digraph arc put one optional implication, active weight one and inactive weight $x$. Assign an arc to any one bag containing both its endpoints.

Let $P(z,x,y)$ be the weighted sum over switch parity vectors admitting a lift. Because no primary partner is used, all $2^{|V|}$ primary parity vectors give the same count. Thus the full weighted image size is $2^{|V|}P(z,x,y)$.

## The coefficient that detects a feedback arc set

Let $\mathcal U=\{0,1\}^{V}$ be the set of primary assignments. For a switch parity vector let $S\subseteq\mathcal U$ be the set admitted by its active constraints. Substitute

$$
\mathbf 1[S\ne\varnothing]=\sum_{\varnothing\ne T\subseteq S}(-1)^{|T|+1}.
$$

For a nonempty $T\subseteq\mathcal U$, the sum over switch parities factors because each switch checks only whether all points of $T$ satisfy its active constraint. No term for the empty $T$ is included. Write $[T\models F]$ for the indicator that every point in $T$ satisfies $F$.

Set $y=-1$. For a pair in bag $B_i$, put $A=[T\models x_u\to x_v]$ and $B=[T\models x_v\to x_u]$. The three switches give

$$
(1+zA)(1+zB)(1-AB).
$$

This factor is zero if both indicators hold, is one if neither holds and is $1+z$ if exactly one holds. The two unit factors for a vertex kill every $T$ on which that coordinate is constant. Let $d=\sum_i\binom{|B_i|}{2}$. When taking the coefficient of $z^d$, only those $T$ remain for which the projection to every bag is a full threshold chain, each with leading coefficient one. Indeed, the coordinates in a bag are then pairwise comparable and distinct as Boolean functions on $T$. Sort them in increasing order to obtain $x_{v_1}\le\cdots\le x_{v_s}$. Every point on the bag is one of the $s+1$ threshold words for that order. An omitted interior threshold would make two consecutive coordinate functions equal. Omission of the all-zero or all-one endpoint would make one coordinate constant. If a bag is empty, a nonempty $T$ projects to its one empty threshold word without further tests.

The allowed orientations of the graph arcs contribute $x+[T\models x_u\to x_v]$ per arc $u\to v$. For any fixed tuple of full bag chains of $T$, this product enumerates precisely the deletion sets whose retained arcs respect the associated bag orders. Its exponent of $x$ is the number of deleted arcs.

It remains to sum $(-1)^{|T|+1}$ over all $T$ giving the same full chain in each bag. The induced order of $W$ must agree across bags, since every full bag chain projects to the full chain on its restriction to $W$. Conversely, fix any tuple of agreeing full chains. For each of the $|W|+1$ core threshold words $b$, let $A_i^b$ be the set of private assignments in bag $i$'s chain at that word. Each $A_i^b$ is nonempty. At core word $b$ the section $T_b$ ranges over subsets of $\prod_i A_i^b$ that project onto all of the $A_i^b$. The choices at different core words are independent. For arbitrary finite nonempty sets $A_1,\ldots,A_m$, exclusion of missing marginal values gives

$$
\begin{aligned}
\sum_{Q\subseteq\prod_i A_i\, :\, \operatorname{proj}_i Q=A_i\ (\forall i)}(-1)^{|Q|}
&=\sum_{H_i\subseteq A_i}(-1)^{\sum_i(|A_i|-|H_i|)}(1-1)^{\prod_i|H_i|} \\
&=(-1)^{1+m+\sum_i |A_i|}.
\end{aligned}
$$

In the middle sum, $(1-1)^0=1$, since only the empty subset remains. Thus only tuples with at least one empty $H_i$ contribute. The sum over all tuples with the power omitted is zero and the sum over tuples with every $H_i$ nonempty is $(-1)^{m+\sum_i|A_i|}$. This proves the identity. In particular, the identity also covers a petal with no private vertices, whose corresponding set has one empty assignment.

Since $\sum_b |A_i^b|=|B_i|+1$, the total for each compatible tuple is the same sign

$$
(-1)^{1+(|W|+1)(m+1)+\sum_i(|B_i|+1)}.
$$

Consequently, up to this known sign, $[z^d x^j]P(z,x,-1)$ counts the pairs consisting of a deletion set of size $j$ and a compatible tuple of bag orders for its retained arcs. Summing over $0\le j\le q$ tests a feedback arc set of budget $q$. For $q=0$ only the constant coefficient in $x$ is used. If $q>|E|$ one can cap it at $|E|$.

## Removing the weights

To give multiplier two to the even phase of a switch $(a,b)$ and multiplier one to the odd phase, attach a fresh pair $(c,d)$ and impose $c\le a,b\le d$, meaning $c\le a$, $c\le b$, $a\le d$, $b\le d$. At $(a,b)=(0,0)$ this pins $c=0$ and leaves $d$ free. At $(a,b)=(1,1)$ it pins $d=1$ and leaves $c$ free. Each raw lift at the even phase therefore extends to both new parities. At either odd raw pair the new raw pair is $(0,1)$, allowing only one new parity. To double the odd phase instead, replace $b$ by $\neg b$ only in these four clauses. For a fixed switch parity the available extensions of each fresh parity coordinate are independent of the original switch's raw orientation. Thus passing from raw lifts to their distinct parity vectors multiplies the count by the intended weight. Using $j$ fresh pairs gives multiplier $2^j$ on the chosen phase. The zero-copy case gives multiplier one.

The degrees $d_z,d_x,d_y$ in $z,x,y$ are bounded by $2d, |E|, d+2\sum_i|B_i|$, respectively. If there are $s$ switches, each coefficient of $P$ is a nonnegative integer at most $2^s$. Set $B=2^{s+1}$ and evaluate at

$$
(z,x,y)=\bigl(B, B^{d_z+1}, B^{(d_z+1)(d_x+1)}\bigr).
$$

These weights are powers of two with polynomially bounded exponents. Implement the evaluation by the multiplier construction and divide the oracle's output by $2^{|V|}$. Each monomial $z^a x^b y^c$ contributes to the distinct base-$B$ digit $a+(d_z+1)b+(d_z+1)(d_x+1)c$, without carry. Read the digits, then substitute $y=-1$ and compute the indicated coefficient sum. The unweighted instance and the digit extraction have polynomial size and bit complexity. Alternatively, evaluation at a tensor grid of powers of two and exact interpolation use polynomially many smaller queries.

Every switch pair fits in a new bag with its one or two primary endpoint pairs, attached to its original bag $B_i$. Each multiplier pair attaches in a two-pair bag with its switch. Thus the width of every supplied decomposition is at most $\max_i(|B_i|-1,2)=O(k)$. The exact unweighted oracle with the proposed running time would therefore give a $2^{o(k\log k)}N^{O(1)}$ algorithm for the source thin Hitting Set problem, contradicting ETH.

The lower bound concerns exact counting. It is a polynomial-time reduction with postprocessing of one exact count. Signed polynomial coefficients occur only in the external computation. The queried instance is an ordinary raw 2-CNF with all pair parities counted once.

## Pathwidth and bounded occurrence

The same lower bound holds with a supplied path decomposition, a pair graph of maximum degree three, and at most five retained raw clauses per raw coordinate. First turn the constructed decomposition into a path by keeping $W$ throughout, sweeping the bags $B_i$ one at a time, and visiting one switch and one of its multiplier pairs at a time while keeping its bag's primaries. This has width $O(k)$. Repeat bags as needed so each original clause is assigned to its own bag.

Replace every pair in every bag by a fresh copy, carrying both raw coordinates. For consecutive bags with an occurrence of the same old pair, enforce coordinatewise equality of the copies using four binary clauses. Use copies in the assigned bag for every original clause. A pair's occurrences in the old path were contiguous, so the satisfying assignments before and after replacement are in bijection by copying both raw bits. This induces a bijection on the parity images by copying the parity coordinate at each replaced pair. A copy has at most two neighboring copies and at most one neighbor from its assigned original clause. Each raw coordinate occurs in at most four equality clauses and one original clause. The new path alternates the copied bags and the unions of consecutive copied bags, giving at most twice the previous bag size. All size increases are polynomial.

## Lean verification

[MarginalCoverSign.lean](MarginalCoverSign.lean) proves the signed sum over subsets with all marginal projections full, for arbitrary finite nonempty factor types. [ParityPairWeight.lean](ParityPairWeight.lean) proves the parity multipliers, including uniqueness at fixed raw bits. The reductions and the coefficient extraction are proved in the text.
