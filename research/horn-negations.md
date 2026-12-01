# Optimal negation count for two Horn supports

Let $P,Q\subseteq\{0,1\}^m$ be disjoint and closed under coordinatewise meet. A separator must return true on $P$ and false on $Q$. The inputs outside these supports are free. Projections of Horn model sets meet the closure assumption. With constant true endpoint predicates in a two-transition graph, the agreement on the middle support is exactly the coherent-cut requirement.

If either support is empty, a constant separator suffices. Otherwise let $p_0$ be the least member of $P$. From $p_{j-1}$ take the least member $q_j$ of $Q$ above $p_{j-1}$, if one exists. From $q_j$ take the least member $p_j$ of $P$ above $q_j$, if one exists. Stop at the first failure. Each nonempty upper slice is meet-closed, so it has a least member. Consecutive thresholds are distinct because the supports are disjoint. This yields a strictly increasing alternating chain, and the number $D$ of its $Q$ points is at most $m$. For explicit Horn descriptions, least public extensions are computed by adding the required public bits as positive units, running Horn forward chaining on all the variables, and projecting the resulting least model.

## Exact minimum

Write $U_j(x)=[x\ge q_j]$ for $1\le j\le D$, and let $r(x)$ count these satisfied thresholds. They are nested, so $r(x)$ is the index of the last one met, or zero if none is met. Put $A_j(x)=[x\ge p_j]$ for each existing $p_j$ and use $A_j=0$ otherwise. Set
\[
F(x)=A_{r(x)}(x).
\]
If $x\in P$, the least $P$ point above $q_{r(x)}$ exists and lies below $x$. When $r(x)=0$, use the least $P$ point $p_0$. Thus $F(x)=1$. If $x\in Q$ and $A_{r(x)}(x)=1$, the slice of $Q$ above that $p_{r(x)}$ contains $x$. Its least element is the next $q_{r(x)+1}$ and lies below $x$, contradicting the last-threshold condition. Thus $F(x)=0$.

Along any increasing chain, $r(x)$ is nondecreasing. At a fixed rank the output is the monotone function $A_j$. Hence every drop from true to false consumes a rank increase and there are at most $D$ drops. Conversely, the alternating chain itself forces $D$ drops in every separator. Markov's inversion-complexity lower bound therefore gives exactly
\[
t=\left\lceil\log_2(D+1)\right\rceil
\]
as the required number of NOT gates, with the matching size bound below. [Markov, On the inversion complexity of a system of functions](https://doi.org/10.1145/320941.320945)

## Linear ordinary size at the same negation count

All wires $U_j$ and $A_j$ are conjunctions of nested sets of input bits. Maintain a running conjunction as new bits enter. This uses at most $m$ AND gates with constants available. Set $U_j=0$ for $j>D$ and use $U_0=1$.

Compute the $t$ binary digits of $r(x)$ from most to least significant. After fixing the digits above position $s$, maintain the one-hot mask $E_p$ for each possible value $p$ of that higher prefix. The next bit is
\[
B_s=\bigvee_p \bigl(E_p\wedge U_{p2^{s+1}+2^s}\bigr).
\]
Use a single NOT on $B_s$, then form the new masks $E_p\wedge\neg B_s$ and $E_p\wedge B_s$. The mask invariant follows from the threshold halfway through each interval of ranks having prefix $p$. With $h$ masks at one level, the bit and new masks use at most $4h$ ordinary gates, including the one NOT. The sum of the mask counts over all levels is $2^t-1$. After the last level, output the OR of $E_j\wedge A_j$ over $0\le j\le D$. Since $2^t\le 2(D+1)$ and $D\le m$, all gates total $O(m+1)$, and the construction uses exactly $t$ NOT gates. The case $t=0$ uses only the initial threshold.

The same exact negation characterization holds for a prescribed set of readable coordinates if the projected supports are disjoint. Project both supports first. They remain meet-closed, and a separator on the projection lifts by ignoring the other inputs. If the projections intersect, the prescribed coordinates cannot support any separator.

## Minimizing support at a fixed negation budget

Suppose $P$ and $Q$ are given as projections of finite Horn systems. With budget $t$, put $r=\min(2^t,m+1)$. A set $S$ of readable bits admits a separator with at most $t$ NOT gates exactly when the projections $P_S,Q_S$ have no weakly increasing sequence
\[
p_0\le q_1\le p_1\le q_2\le\cdots\le q_r,
\qquad p_j\in P_S,\quad q_j\in Q_S.
\]
A point in the intersection gives a constant sequence. For disjoint projections all the comparisons are strict. The greedy least-element chain is coordinatewise below every such sequence by induction, so the longest sequence has $D$ negative points. When $2^t\le m+1$, the condition is $D<2^t$. When $2^t>m+1$, disjointness is enough because $D\le m$.

Make $2r$ independent copies of the original Horn systems in alternating order, with separate private variables in every copy. For each $j$ and adjacent pair of copies add the implication $s_j\land x_{a,j}\to x_{a+1,j}$, where $s_j$ selects bit $j$. Fixing the selector inputs gives a Horn system that is satisfiable exactly when the weak sequence exists. A monotone AND/OR circuit for forward saturation accepts precisely when this system derives false. The number of copies is at most $2(m+1)$, so the circuit size is polynomial in the Horn input size and $m$. Its minimum satisfying weight is the exact minimum support at budget $t$. The two-edge reduction from monotone circuit satisfiability already uses a conjunction separator whenever a support works, so the same optimization hardness holds for every fixed $t$, including zero.

## Negations in coherent cuts with many layers

An ordered list on $k$ distinct positive bit tests returns $b_j$ when the first $j$ tests are true and either the next test is false or $j=k$. Let $D$ count adjacent transitions $b_{j-1}=1,b_j=0$ in its $k+1$ output bits. On an increasing input chain the true prefix length can only increase, so each drop in the list output consumes one of these $D$ transitions. Turning on the tested bits in list order attains all $D$ drops. Since adjacent drops cannot share an output position, $D\le\lceil k/2\rceil$.

Compute the prefix conjunctions of the tested bits in at most $k$ AND gates. Use only the conjunctions at the $D$ drop positions as the nested thresholds in the rank decoder above. Between successive drop positions the bit sequence is nondecreasing, hence the output within each interval is another prefix conjunction or a constant. The result computes the same list with $O(k+1)$ ordinary gates and exactly $\lceil\log_2(D+1)\rceil$ NOT gates, optimal for that particular function. Applying this implementation to every label of a coherent Horn cut gives the simultaneous linear size and logarithmic negation bounds per layer on the prescribed support.

The universal negation bound is attained on two edges. Take the inconsistent chain $\top\to x_1, x_1\to x_2,\ldots,x_m\to\bot$. Assign its rules alternately to the two edges, starting with the second edge. A word whose first $j$ bits are one and whose remaining bits are zero violates exactly rule $j+1$. The middle label must alternate between true and false along these $m+1$ words, starting with true. Thus it requires $\lceil\log_2(\lceil m/2\rceil+1)\rceil$ NOT gates, and every bit is essential. This example uses rules of width at most two.

The claims in this note are mathematical.
