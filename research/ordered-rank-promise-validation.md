# The width threshold for certifying a uniform rank promise

Take an explicit finite list of order-preserving updates of a fixed chain. A layer is either constant as an instruction or selects one of two supplied updates by reading one address of a public Boolean assignment \(x\). Node tables and the layer list are part of the instance. Let \(F_x\) be the composition in chronological order.

**Theorem.** On three states, deciding whether \(\operatorname{rank}F_x\ge2\) for every \(x\) is polynomial time. On four states, this decision is coNP-complete even with all of the following constraints.

- Every update is nondecreasing, idempotent, fixes state 0 and has rank at least two.
- The input-dependent slots read each public bit exactly once in each of two fixed permutation passes.
- Each complete product has rank one or two. The start at 0 is safe when the terminal forbidden state is 3.

For a CNF with \(v\) variables, \(m\) clauses and \(\ell\) literal occurrences, the reduction uses \(2v+\ell\) input bits and \(O(v+m+\ell+1)\) layers. The explicit list costs \(O((v+m+\ell+1)\log(v+\ell+2))\) bits. The layer address is its ordinary binary index. The hardness concerns validation of the promise jointly over all public inputs. The label \([q=0]\) itself gives a coherent cut on every instance of the construction.

## Three states

An individual rank-one update collapses the full product to rank one. When all chosen updates have rank at least two, discard identities. Every remaining table has rank two, since the only order-preserving bijection of a chain is the identity. After the first such update, the image has size two. As long as the next table is injective on the previous two-point image, the new image is the entire image of that table. Thus a collapse occurs exactly when two consecutive nonidentities have rank two and the second identifies both points in the image of the first.

Enumerate the candidate positions \(i<j\) and their two tables. Check the merge condition on the state tables and require every intervening table to be an identity. Also test possible individual rank-one tables. A choice of table in any slot imposes a unary restriction on its public bit. Intersect these restrictions for each queried address, including repeated addresses. The test takes polynomial time in the explicit list, and a consistent choice is exactly a public assignment witnessing rank one.

## Dependence on the number of raw reads

Suppose each table can instead be selected by an explicit decision tree of depth at most \(d\) on raw public bits. Requiring a particular table is expressed by forbidding every root-to-leaf conjunction that outputs another table. This gives a CNF of width at most \(d\), including for adaptive reads. Thus at three states the preceding algorithm works for \(d\le2\) using 2-SAT. At two states a product loses rank if and only if one of its letters is constant, which can be tested by checking the consistency of any leaf outputting a constant.

At depth three, three states suffice for coNP-hardness. Start with table \(011\), which sends the nonzero states to 1. For every clause of a 3-CNF, use the table \(022\) when the clause is false, and the identity when it is true. End with \(002\). When some clause is false, the first \(022\) sends the live state from 1 to 2 and it stays there, so the product has rank two. If every clause is true, the live state remains 1 until the last table sends it to 0, giving rank one. All tables are idempotent. This proves a sharp distinction between two and three raw reads on three states.

## Four states

Use state 0 as an anchor, states 1 and 2 as live states, and state 3 as an absorbing failure state within the tests. All tables fix 0. The initial preset sends the other three states to 2. Use these four operations within the tests:

- Write a flag by setting both live states to 1 or both to 2, while fixing 0 and 3.
- On a selected bit, send 2 to 3 and preserve 0, 1 and 3. On an unselected bit use identity.
- At a clause mark, set both live states to 1 if the mark is one and use identity otherwise.
- At the end of a clause, send state 2 to 3.

Every table in this schedule is idempotent and order-preserving and has rank at least two. The final cap sends states 0, 1 and 2 to 0 and fixes 3.

Introduce two allow bits \(a_i^+,a_i^-\) for the signs of each variable and a bit \(z_o\) for each literal occurrence. In the first pass, group occurrences by \((i,\mathrm{sign})\). Read the sign's allow bit, writing 1 if allowed and 2 otherwise. For each occurrence of that sign, apply the selected-bit failure update controlled by \(z_o\). An asserted occurrence in a disallowed sign causes failure.

In the second pass, read each pair of allow bits. The first bit \(a_i^+\) writes 2 if it is one and 1 otherwise. The failure update controlled by \(a_i^-\) then rules out both allow bits being one. After all pairs, process occurrences in clause order. Begin a clause by writing 2, scan its marks into state 1, and apply the clause-end test. This fails exactly when all marks in the clause were zero, including for an empty clause. The input-dependent positions in both passes are permutations of the same addresses.

A satisfying assignment makes precisely its true signs allowed and sets each occurrence bit to its literal truth value. It passes every test. Conversely, if every test passes, each clause has a marked occurrence of an allowed sign, and no variable has both signs allowed. Extend the resulting partial choice to a Boolean assignment. It satisfies the CNF. The start track from 0 stays at 0. Every track from a nonzero state starts the tests at 2 and stays live exactly when all tests pass. After the final cap the whole map is \((0,0,0,0)\) on a passing assignment and \((0,3,3,3)\) otherwise. It follows that the rank promise holds on all public inputs exactly for unsatisfiable formulas. Checking one supplied \(x\) is polynomial time, giving coNP membership.

The two Boolean scans also yield the dual width-three example for *existence* of rank two, with state 0 now the absorbing failure state and the live states 1,2. An allowed sign writes 2 and a disallowed sign writes 1. A selected mark sends 1 to 0 and fixes 2. At a clause start write 1, marks write 2, and at the clause end send 1 to 0 and then cap 2 to 1. Start and end with the map sending 2 to 1 and fixing 0,1. The full product is zero on failure and \((0,1,1)\) on success. This illustrates the distinction between existence and validity for every public input.

The fixed-zero three-state ordered monoid has prior NP-hard program satisfiability without the read restriction. Prior width-three oblivious read-twice hardness uses arbitrary transition maps. The explicit rank-promise result above controls the direction of the rank test, the order of states and the full product. [Barrington et al., Theorem 8](https://doi.org/10.1007/3-540-44612-5_13) · [Meinel and Theobald, Theorem 4.32](https://book.huihoo.com/pdf/algorithms-and-data-structures-in-vlsi-design/OBDD-Book.pdf#page=85)

[Lean](OrderedRankValidation.lean) checks legality of the four-state tables, their block semantics and both exact product ranks. It also checks the rank calculation of the three-state depth-three construction. The two-pass ordering, CNF encodings and upper algorithms are proved in the text.
