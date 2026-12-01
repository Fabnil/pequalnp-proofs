# Compiling ordered witness cuts for pinned CNFs

Let a CNF have `a` pinned variables `X`, `p` unpinned variables in a supplied order `Y = y₁,…,yₚ`, `m` indexed clauses and `ℓ` literal occurrences. The first witness bit is the most significant one, as in `CutWitnessSearch.value`. Put `v=a+p`, let `ℓ_X` count pinned occurrences, and write `V(X,Y)` for satisfaction of the CNF under the combined assignment. Clause indices preserve identities even when two witness parts coincide. A clause can be empty or contain repeated literals. An unused variable can occur anywhere in the supplied order.

## Structural condition and compiler

For every clause `c` that contains a witness variable, let `first(c)` and `last(c)` be its first and last witness positions. Define

```text
B_t = { c : first(c) ≤ t < last(c) }
S_t(u) = { c ∈ B_t : some witness literal is true under prefix u }
S_t = { S_t(u) : u ∈ {0,1}^t }
W = max_t |S_t|.
```

The pins do not occur in these definitions. Neither satisfaction nor extendibility is required of the prefixes. For a proposed bound `w ≥ 1` and a given order, the compiler below either verifies `W ≤ w` and emits a circuit or finds a layer with more than `w` states. For a family to use the result uniformly in polynomial time, it suffices to provide such an order and a polynomial bound by a deterministic polynomial-time algorithm.

For each clause form a shared signal `H_c(X)` equal to the OR of its pinned literals. An empty OR is false. The global initial guard `H_*` is the conjunction of `H_c` over clauses without witness occurrences. Let `Hit(i,b)` be the clause indices for which setting `y_i=b` makes at least one of its `y_i` literals true. From a state `S` after `i−1` witness bits, the edge for bit `b` is

```text
U = S ∪ Hit(i,b)
next(S,b) = U ∩ B_i
G(S,b)(X) = AND_{c : last(c)=i and c∉U} H_c(X).
```

Enumerate each reachable state exactly once by starting with the empty state and inserting the two successor bitsets of each state in a trie at the next layer. This enumerates precisely `S_t`. To see the induction, a previously hit clause that is still open or closes at `i` is in `S` if it has a processed witness occurrence. A clause first seen at `i` can be hit only by `y_i` so far. These are all cases that influence the successor or an expiring guard. A clause with first and last witness position at `i` is checked on this edge even though it appears in neither frontier. Each clause with witness occurrences is checked exactly at its last witness variable. Hence `V(X,Y)` holds exactly when `H_*(X)` holds and the unique path spelled by `Y` passes all its guards. An empty clause gives a false initial guard. For `p=0` the sole path is empty and validity is exactly `H_*`.

Stop if inserting a new bitset would create state `w+1` at a layer. With `N=v+m+ℓ+1`, dense bitsets of length `m` give a deterministic `O(N+p w(m+1))` word-RAM construction and recognition bound. Precompute the hit and frontier masks and the lists of expiring clauses, scan each mask at most once per edge and use a binary trie for membership. Indices have logarithmic size in the allocation, with the usual separate cost of reading the binary bound `w`. This gives polynomial bit complexity in `N+w`. The construction never loops over assignments to pins or complete witnesses. Its work is output-sensitive in the bound on states. In particular, for an exponentially large `w` the time bound may itself be exponential. The theorem does not supply an algorithm that searches for the order.

## One circuit for all pins and suffix addresses

For `J ∈ {0,1}^p` define `T(X,J) = [∃Y ≥ J, V(X,Y)]`. A backward computation at each state produces two wires `D_S` and `Q_S`. The former asserts the existence of any future continuation passing the remaining guards and the latter requires its witness suffix to be at least the corresponding suffix of `J`. Set both to true at the final state. For `S` after `i−1` bits, use the already computed wires of both successors:

```text
R_b = G(S,b) AND D_next(S,b)
Z_b = G(S,b) AND Q_next(S,b)
D_S = R_0 OR R_1
Q_S = (NOT J_i AND (Z_0 OR R_1)) OR (J_i AND Z_1).
```

When `J_i` is zero, bit zero requires the suffix comparison again and bit one eliminates it. When `J_i` is one, only bit one is allowed and the comparison continues. Induction from the terminal state gives the two meanings. The threshold and existence outputs are `H_* AND Q_root` and `H_* AND D_root`.

Use fan-in-two AND and OR, unary NOT, arbitrary fan-out, and taps into a single topologically ordered straight-line circuit. Two zero-input gates can supply the constants even with no inputs. At most `a+ℓ_X` gates suffice for shared negated pins and pinned ORs. Each clause with witness occurrences contributes a conjunct to at most `2w` expiring-edge guards, and each other clause contributes at most one initial conjunct. Guard gates therefore cost at most `2wm` in all. The displayed recurrence takes nine gates per nonterminal state and at most `p` shared negated threshold bits. For `T` alone the budget is

```text
g = a + ℓ_X + 2wm + 9wp + p + 3.
```

The two constant gates and the last AND are included in `+3`. One additional AND emits the existence output. Guard constants and state destinations are fixed during compilation. With one pin port per pinned variable, the threshold circuit has exactly `a+p` bit ports. The state indices are compile-time labels. No addresses for states or tables are additional inputs. In the project's `Cb` convention, a bundled circuit can be appended to an arbitrary valid prefix by rewiring references to earlier input taps. The full `Fin v` pin word of `SparsePinnedTriples` uses only its `a` pinned coordinates.

## Coherent cut and sparse triples

Use `OrderedCutBlock` with one block for each pinned word and `K=2^p` verifier tests per pass. Each block has `2K+3` transitions: entry, `K` set scans, expose, `K` clear scans, exit. The full schedule has `2^a(2K+3)` transitions. The graph has four states, and a cut label equals one on state 0 and zero on states 2 and 3 at each layer. It labels state 1 as follows:

| Layer in a block | State 1 label |
| --- | --- |
| Block start and overall terminal | `true` |
| After entry through the start of the clear scan | `T(X,0)` |
| Before clear test `j` | `T(X,j)` |
| After the final clear test, before exit | `false` |

Indeed, entry maps both low states to 0. A `setBit` edge out of a low state requires a passing test and hence `T(X,0)=true`. Expose fixes the low states. A true-to-false drop in the clear scan implies `V(X,j)` because the suffix sets differ just by `j`, with the empty suffix sentinel at `j=K`. The clear edge then sends state 1 to 0. At other clear steps the state-1 label can stay the same or the edge sends state 1 to 0. Exit sends the included state 0 to itself. The initial and terminal labels satisfy the prescribed start and reject conditions. This is exactly the tail-label construction for the original update schedule, with the list of tests used for mathematical semantics.

For a cut on ordinary binary time, use `8K` transitions per pin word. Put entry at offset `K−1`, the first scan at `K,…,2K−1`, expose at `2K`, the clear scan at `4K,…,5K−1`, and exit at `6K−1`. All other transitions are identities. A layer has leading terminal bit `e`, then the `a` block bits, three phase bits `tag` and the low `p` bits `J`. Only `e=1` with the remaining bits zero is a valid terminal address. The two state bits are `q₀,q₁`, with high states identified by `q₁=1`. Reuse the existence and threshold outputs of the same DAG. Define the full cut by

```text
NOT q₁ AND (NOT q₀ OR e OR [tag ∈ {0,6,7}]
  OR ([tag ∈ {1,2,3}] AND exists(X)) OR ([tag = 4] AND T(X,J))).
```

There are `a+p+6` time and state ports in all and at most `g+O(1)` gates. The transition description itself uses the original CNF verifier once and fixed masks for the boundary steps. Its size is polynomial in the indexed description of the formula. Identity padding keeps the labels constant between consecutive original updates and does not change the cut conditions. Deleting the identity steps recovers the unpadded trace with the same clear-column labels. `OrderedWitnessCut.cmp_witness_of_ordered_cuts` queries only the clear column at state 1. Its `query` can be just `T` with budget `g`, since restriction to that column sets the phase and state fields to constants. Its distinguished address `value(y)` matches `y` on the threshold ports and the pinned coordinates of `X` on the remaining ports. One fixed wiring map serves every queried pinned assignment.

The theorem of `OrderedWitnessCut` then yields a `p`-output selector with budget `pg+2`, satisfying `V` whenever any extension exists. Because this particular cut column is an exact suffix threshold, the selector is the lexicographically largest feasible witness. Pinned output bits are already raw input taps. The promise transfer `bits_to_sparse_on` gives one board-output circuit on the feasible pins at budget `pg+2+6(v+ℓ)`. For the unpromised `sparse_reduction` transfer, the additional hypothesis is `∀X ∃Y, V(X,Y)` so that this constructed selector is a satisfying total selector. On unsatisfiable pins the existence output remains valid, and no cover assertion is made. The board sizes and uniqueness are those of `sparse_reduction`, namely `7v+6ℓ+m` vertices, at most `6(v+ℓ)` triples and a unique cover of size `2(v+ℓ)` for each satisfying combined assignment. [Ordered witness theorem](https://github.com/Fabnil/pequalnp-proofs/blob/b974567fb195b76d45a40671524ec01f2dfd477a/research/OrderedWitnessCut.lean#L181) · [Sparse reduction](https://github.com/Fabnil/pequalnp-proofs/blob/6a9668c947ca2972d1a0089a990c288d43c9ca66/research/SparsePinnedTriples.lean#L2082)

The guarded automaton also permits direct extraction with a better gate bound. Compute the `R_b,D` wires alone at cost three gates per state. Process states forward with one-hot signals `P_S`, starting at the empty state. Form `E₁=P_S AND R₁` and `E₀=P_S AND NOT R₁`, emit the OR of the `E₁` wires at that layer and OR together the edge signals entering each successor to update `P`. At every layer exactly one outgoing edge of the current state is chosen. Whenever `H_* AND D_root` is true, the current state always has a viable continuation, and bit one is chosen exactly when it has one. This proves lexicographic maximality and satisfaction. The gates for `D,R`, edge signals, output OR and routing ORs are bounded by `3+3+1+2=9` per nonterminal state. Thus a selector and the existence bit have joint budget at most `a+ℓ_X+2wm+9wp+3` and the corresponding sparse transfer adds `6(v+ℓ)`. This also provides a second cut compiler by comparing the compiled selector with `J` and gating the comparison with the existence bit. The direct extraction uses the stronger guarded automaton description. Bisection still applies when only an arbitrary coherent-cut circuit is available.

## Range and limits of the condition

For `p≥2`, consider the pins `r,x₁,…,xₚ`, witnesses `y₁,…,yₚ` in that order, and the family

```text
C_i = (x_i OR NOT y₁ OR … OR NOT y_i)     (1 ≤ i ≤ p)
D_i = (r OR NOT y_i)                      (1 ≤ i ≤ p)
E   = (NOT r OR y₁ OR … OR yₚ).
```

For `r=0` the sole witness is all zero. For `r=1`, setting only `yₚ=1` always works. A selector independent of pins cannot serve both modes. In each internal frontier the open `C_i` all have the same prefix OR of negative literals and `E` has the OR of positive literals. The two bits have at most three joint possibilities, according to whether the nonempty prefix is all zero, all one or mixed. No `D_i` crosses. Thus `W≤3` even though, after pin literal deletion, the incidence graph contains `K_{⌊p/2⌋,⌊p/2⌋}` between early witness variables and late `C_i` clauses and has unbounded treewidth. Each `C_i` is essential before pin deletion. Set `r=1`, all witnesses to one, and only `x_i` to zero. Exactly `C_i` fails. The exact largest witness on `r=1` copies the all-ones word except at the first index with `x_i=0`, if any, where it chooses zero. This is a uniform example with unbounded residual incidence treewidth. Its high-incidence clauses have unbounded length.

For comparison, consider `(x_ij OR y_i OR y_j)` for every pair `i<j`, with a private pin `x_ij` and with `p≥2`. Under every witness order, each processed variable has a clause with an unprocessed variable until the final layer. That row's prefix-hit bit equals precisely the processed bit, so `|S_t|=2^t` for `0≤t<p`. Consequently `W=2^{p−1}`, even though the all-ones witness works identically and the exact suffix predicate is constant true. Every clause is essential in this pinned formula, by setting just its private pin and its two witness bits to zero and all other pins to one. The width condition can reject a verifier relation having an elementary shared cut. In particular bounded clause width and total extension alone do not give a polynomial bound on `W`.

There is also a general arity limitation. Suppose the residual witness clauses have at most `k≥2` distinct witness variables. Delete clauses tautological in witness literals first. At a cut let `u_t` count processed variables occurring in at least one crossing clause. Give those variables uniform independent values. For a resulting state `S`, let `f(S)` count the variables forced by unhit rows. Every variable in such a row is forced to falsify its literal, so `Pr[S]≤2^{−f(S)}`. Each processed variable occurs in a row with at most `k−1` processed variables, which is unhit with probability at least `2^{−(k−1)}`. Therefore `E[f]≥u_t/2^{k−1}`. Sum the inverse probability over the distribution of realized states and use convexity of `2^f`:

```text
|S_t| = E[1/Pr[S]] ≥ E[2^f] ≥ 2^(E[f]),
u_t ≤ 2^(k−1) log₂ |S_t|.
```

For residual 3-CNF there is a sharper `u_t≤2 log₂ |S_t|`. Every crossing row has at most two processed variables. Take an inclusion-minimal subfamily of rows covering all those variables. Each retained row has a private variable, otherwise it could be removed. The singleton rows are therefore isolated, and the size-two supports form disjoint stars because every edge has a degree-one endpoint. In a star with `q` leaves, let `q₀,q₁` count the center signs falsified respectively by center 0 and by center 1. Each fixing gives `2^q₀` or `2^q₁` distinct star signatures by independently varying the corresponding leaf bits. These two sets intersect exactly in the all-hit signature because the unhit rows in the two cases use disjoint arms. Thus the number of signatures is `2^q₀+2^q₁−1≥2^((q+1)/2)`. The inequality follows from the larger exponent when `q₀≠q₁`, and from `2^(r+1)−1≥2^(r+1/2)` for equal `q₀=q₁=r≥1`. A singleton contributes two signatures. Independent components multiply, proving the bound. Disjoint crossing pairs attain equality.

The bags consisting of `y_i` and the processed variables touching a crossing clause just before `y_i` form a path decomposition of the residual primal graph of width at most `max_t u_t`. A pair in a clause is contained in the bag of its later variable, and each variable stays in consecutive bags until its last future neighbor. To cover the incidence graph, insert a bag with the clause vertex at a bag containing all variables of that clause, for example at its last witness position. This increases width by at most one. Conversely `|S_t|≤2^{u_t}` for any clause lengths, since processed variables outside these rows cannot affect their hits. For each fixed `k`, polynomial `W` therefore entails logarithmic residual pathwidth along the supplied order. The dense positive example uses unbounded clause width.

## Closest known constructions and project interfaces

At a fixed layer, `S_t` is the family of precisely satisfiable sets of the crossing clauses restricted to processed witness variables. More concretely, for the residual clause-variable graph, order clause leaves immediately after their last witness variable in the supplied witness order. At the boundaries after all such leaves, the resulting linear ps-width cut has forward value `|S_t|` and reverse value one. At an intermediate cut between a variable and some of its expiring clause leaves, each hit pattern is still determined by the preceding state and the single new variable, so its forward value is at most `2W`. This is a specialization of the primary ps-width construction. The added outputs here are a shared circuit in symbolic pin variables, the exact ordered threshold, and its wiring through the project's coherent-cut and sparse-triple interfaces. [Sæther, Telle and Vatshelle, §2.2–3](https://arxiv.org/pdf/1402.6485)

Bova and Slivovsky construct an OBDD by merging identical whole residual subterms of a CNF under an order. The frontier compiler merges prefixes with the same hit pattern on open witness clauses and leaves closed clauses as symbolic edge conditions. This distinction can remove an exponential blowup at the witness-to-pin boundary. For `∧_i(x_i OR y_i)`, processing all `y_i` first has `W=1` and leaves `2^p` distinct functions of `X` in a full-variable OBDD at this fixed boundary. That example allows a compact OBDD under a different, interleaved order. [Bova and Slivovsky, Definition 1 and Theorem 1](https://arxiv.org/pdf/1411.5494)

`OrderedCutFromWitness.fromPicks_valid` constructs a coherent trace from a listed choice in each populated block. `OrderedWitnessCut.cmp_witness_of_ordered_cuts` instead starts with a compiled shared cut, and the sparse-triple gate transfer starts with an already compiled selector. The structural compiler supplies the cut or the selector using the formula, pin partition and witness order. Its quantitative bound concerns explicit circuits in this model. Turning an arbitrary per-input existence assertion into a polynomial-size shared circuit would require a further result. [Coherent cut from choices](https://github.com/Fabnil/pequalnp-proofs/blob/b974567fb195b76d45a40671524ec01f2dfd477a/research/OrderedCutFromWitness.lean#L157)

## Branch decompositions allow arbitrary prescribed witness orders

The width assumption can use a supplied subcubic tree whose leaves are the residual witness variables and indexed clauses. For a directed tree cut from side `A` to side `B`, its message is the family of subsets of the clause leaves of `B` hit by assignments of the witness leaves of `A`. The maximum message size over both directions of all edges is the residual PS-width of this decomposition. Verify a bound `k≥1` directly. A leaf-side message has at most two bitsets. On an internal side the endpoint has at most two incoming pieces. Project each incoming message to the clauses of `B` and take all pairwise unions. Independence of assignments on the incoming pieces proves equality with the desired outgoing message. The dependency graph is acyclic because the incoming side is strictly smaller than the outgoing side. Memoize the two directions of each edge and stop when an actual message exceeds `k`. With bitset tries the word-RAM cost is `O(N+(p+m)k²(m+1))`, plus reading the claimed bound. This verifies the supplied tree without a SAT oracle or a full truth table. [Sæther, Telle and Vatshelle, Theorem 1](https://arxiv.org/pdf/1402.6485)

Introduce a separate proxy variable `z_c` for each clause and form `G(Y,Z)=∧_c(C_c^Y(Y) OR z_c)`, where `C_c^Y` is its witness part. Replace each clause leaf by a two-leaf subtree whose leaves are that clause and `z_c`. Cuts keeping the pairs together have the same two hit families as before, because a proxy can hit only its own clause. Each new cut isolates a clause or a proxy and has width at most two. Thus the enlarged decomposition has width at most `K=max(k,2)`. The proxies keep the clauses distinct even if some witness parts coincide. Unused witness leaves and tautological clauses can be removed and degree-two vertices suppressed without increasing width. Apply the structured d-DNNF compiler to `G` using this tree, obtaining `O(K³(p+m))` nodes and wires in time `O(K³ m(p+m))` after reading the formula. Trivial empty inputs can be handled by constants. Binarize any large AND and OR gates with linear overhead in their incoming wires. Binarization preserves decomposability, meaning that AND children have disjoint variable supports. Write `s` for the number of nodes plus wires after binarization. Unused witness coordinates can be set by constant taps. [Bova, Capelli, Mengel and Slivovsky, Lemma 7 and Theorem 1](https://florent.capelli.me/publi/cnf-to-ddnnf-upper-bound.pdf)

Compute the proxy signals `z_c=H_c(X)` and their negations once, at cost at most `a+ℓ_X+m`, and interpret each proxy literal in the DAG by its corresponding signal. All witness literals are individually satisfiable, so set their feasibility bits to true. Propagate feasibility gates `D` bottom-up using AND and OR. AND is sound and complete because its witness supports are disjoint even after the proxy substitution. Shared input pins are fixed throughout this calculation. At the root `D` is the existence bit.

To extract some witness in `O(s)` additional gates, activate the root only if feasible and visit DAG nodes in parent-before-child order. A node is active if at least one incoming parent edge activates it. Active AND gates activate both children. Active OR gates activate the left child if its feasibility bit is true and otherwise the right child. The OR edge flags cost three gates per binary OR. Incoming activation ORs cost at most the number of wires. Each output bit is the OR over active positive occurrences of its witness literal, with empty OR false. Even with shared subcircuits, opposing witness literals cannot both be active. Take two selected paths to opposing occurrences and their first divergence. An OR has only one selected outgoing edge. An AND divergence would put the same witness variable into both child supports, violating decomposability. All selected literals are therefore compatible and precise proxy values make the selected leaves valid. Induction back up the selected proof gives a satisfying assignment whenever the root is active. Counting viability gates, activation flags, incoming ORs and output ORs gives at most `5s` gates beyond the shared pin signals and two constants. Compare the selected word with `J` and AND with root feasibility to get a coherent cutoff in the given witness order. A serial comparator costs at most `5p+1` gates including the last AND. Its only possible drop is at the selected witness, which is enough for a coherent cut.

An exact threshold is also available. Store at each node the lexicographically largest feasible vector on its witness support when feasible, extending it by ones at all other coordinates. At an AND, disjoint supports permit combining the two vectors by copying the right coordinates. At an OR, choose the larger feasible padded vector. Padding correctly maximizes the unconstrained coordinates within the OR's support. With feasibility, a comparison and a shared-bit multiplexer, a binary OR costs at most `8p+5` gates including its feasibility gate. This gives a joint witness/existence network of size at most `a+ℓ_X+m+2+(8p+5)s`. Another `5p+1` gates compute the exact ordered threshold with `a+p` inputs. All gates and upstream wire indices are generated from the supplied tree and formula in polynomial time for polynomial `k`, and the cut/cover wiring above still applies. The arbitrary-cut variant avoids the additional factor `p` by selecting some witness instead of the lexicographic maximum.

For an example, pin `r_i,x_i` and require `u_i=r_i` and `v_i=u_i XOR x_i` for `1≤i≤n`. Each equality uses two binary clauses and each XOR uses the four ternary clauses forbidding its invalid assignments. There is exactly one witness per pin word. Group each pair `u_i,v_i` and its clauses in a subtree. Different components have no residual incidences, and a cut within a component sees at most its two variables, so the branch PS-width is at most four. In the prescribed order `u₁,…,uₙ,v₁,…,vₙ`, the midpoint crosses the XOR clauses, whose hit signatures recover all `u_i` independently. Consequently `W≥2^n`. The branch-based compiler gives a polynomial-size cut in this order. An interleaved order could also use the narrower frontier compiler, but it would change which ordered threshold is being computed.
