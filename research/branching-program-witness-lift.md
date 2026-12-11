# Minimum witness extraction from branching programs with few repeated positive tests

Consider a finite acyclic Boolean branching program with each edge labeled by a positive literal \(X_i\), negative literal \(\neg X_i\), or the constant true. A graph path is feasible on a Boolean input when all its labels are true. Assume that the existence of a feasible start-to-accepting-terminal path decides \(f\) on all inputs of weight at most \(d\), that \(f\) has no true input of smaller weight, and that there is exactly one feasible accepting path on every true input of weight \(d\). Deterministic branching programs satisfy the last condition. No promise is required on larger-weight inputs.

For a graph path \(\pi\), write \(U(\pi)\) for the set of its positively tested variables. Call a variable offending on the path if it appears positively at least twice or appears under both signs. Assume that every accepting graph path with \(|U(\pi)|\le d\) has at most \(t\) offending variables. Then a size-\(s\) program gives a division-free arithmetic circuit over every field for
\[
 \sum_{\substack{|W|=d\\ f(\mathbf1_W)=1}}\prod_{i\in W}X_i
\]
of size
\[
 O\left((d+1)^2(s+t+1)\sum_{j=0}^t 4^j\binom Nj\right),
\]
where \(N\) is the number of variables and \(s\) counts vertices and edges. The construction uses the program graph and the bounds \(d,t\). It permits infeasible accepting graph paths, arbitrary multiplicities of the bounded set of offending variables, and unbounded repeated negative queries.

If all offending variables on accepting graph paths with at most \(d\) positive variables belong to a fixed specified set \(J\), the corresponding bound is \(O((d+1)^2 3^{|J|}(s+|J|+1))\). In particular this holds when all offending variables in the start-to-accepting-terminal part of the graph are in \(J\). The latter condition can be checked by reachability. For each \(i\notin J\), test if two appropriately labeled edges can occur on one start-to-accepting-terminal path. This is two positive \(i\)-edges, or a positive and negative \(i\)-edge in either order.

## A local correction of positive and negative labels

Replace the labels \(X_i,\neg X_i\) by separate formal variables \(X_i,Y_i\), and label true edges by \(1\). Let \(P(X,Y)\) be the sum of products of labels of all accepting graph paths. Nodes can compute backward sums over outgoing edges to obtain a size-\(O(s)\) arithmetic circuit, with constants 1 at accepting terminals and 0 at rejecting terminals.

At variable \(i\) use the linear operator
\[
 T_iP=P|_{X_i=0}+X_i\left(P|_{X_i=1,Y_i=0}-P|_{X_i=0,Y_i=0}\right).
\]
It kills every term containing both \(X_i\) and \(Y_i\), replaces every positive pure \(X_i\)-power by \(X_i\), and preserves every pure \(Y_i\)-power. It also preserves the constant case. Put \(D_i=T_i-I\). On a path monomial \(D_i\) is zero unless \(i\) is offending. In every nonzero term of \(D_i\) applied to that monomial, the set of positively tested variables is preserved. These operators commute for distinct \(i\).

For an accepting graph path with at most \(d\) positive variables, all terms in the expansion of \(\prod_i(I+D_i)\) beyond size \(t\) vanish by the promised bound. Hence
\[
 P'=\sum_{S\subseteq[N],\ |S|\le t}\Big(\prod_{i\in S}D_i\Big)P
\]
agrees with \(\prod_iT_i\) on each such path term. In particular every infeasible graph path with at most \(d\) positive variables is removed: it has at least one variable under both signs. Every consistent accepting path is feasible on the input with support precisely \(U(\pi)\). Therefore a consistent path with at most \(d\) positive variables has exactly \(d\). Its transformed path term is \(\prod_{i\in U(\pi)}X_i\) times pure \(Y_i\)-powers at indices outside \(U(\pi)\).

Now substitute \(Y_i=1-X_i\). Path terms from more than \(d\) positive variables cannot contribute to degree \(d\), since every surviving term still contains those positive variables. Each surviving consistent path on \(d\) positive variables contributes exactly its squarefree positive monomial in degree \(d\). Such a path is the unique accepting path at its positive assignment, so every desired coefficient is one. This argument also proves that the transformed polynomial has no nonzero terms of total degree less than \(d\).

Each product of \(j\) operators \(D_i\) expands into at most \(4^j\) copies of \(P\) with substitutions of zeros and ones, multiplied by products of at most \(j\) variables and signs. Homogeneous extraction up to degree \(d\) uses truncated convolution with \(O((d+1)^2)\) overhead. For the fixed set variant directly use \(\prod_{i\in J}T_i\) with three terms per operator. Repeated negative queries can create large formal powers, and their contribution to the minimum layer only uses the constant term after \(Y_i=1-X_i\).

## Boolean circuit proof trees

For a Boolean circuit with negations at inputs, replace graph paths by proof trees obtained by choosing one child at each OR and both children at each AND. Unfold a shared gate separately at each occurrence. A proof tree is feasible when all its leaves' literals are true. An input constant true contributes an empty certificate, and an input constant false has no feasible proof. The sum over proof trees of the products of their leaves has a size-\(O(s)\) arithmetic circuit, replacing OR by addition and AND by multiplication. The same local corrections therefore prove the size bound when the circuit is correct and has exactly one feasible proof tree at each true input of weight \(d\). The offending variables are those occurring positively at least twice or under both signs in the proof tree. Only trees with at most \(d\) distinct positive labels are charged.

Every ordinary AND/OR/NOT circuit has a deterministic negation-normal-form circuit of linear size. Keep two subcircuits for each gate, one for its value and one for its complement, and swap them for NOT. At an OR with inputs \(h,k\), use \(h\lor(\neg h\land k)\) for its value and \(\neg h\land\neg k\) for its complement, using the already built children. At an AND use \(h\land k\) for its value and \(\neg h\lor(h\land\neg k)\) for its complement. The two children of each introduced OR are mutually exclusive on every Boolean input. By induction, each true input therefore has exactly one feasible proof tree in this circuit.

This gives a resource lower bound for arbitrary Boolean circuits after the specified linear-size transformation. For the matching and Hamiltonian targets below, the transformed circuit of any polynomial-size original circuit has an output proof tree with at most \(d\) distinct positive labels and \(\Omega((\log n)^{1/3})\) distinct offending variables. When all output proof trees with at most \(d\) positive labels are consistent, one of these is a feasible proof tree on a minimum witness. The added OR factors make determinism available without an assumption about how original OR inputs overlap.

## Application and an inconsistent-path counterexample

For a bipartite perfect matching or directed Hamiltonian cycle on \(n\) vertices per relevant side, use \(d=n\) and \(N=n^2\) edge variables, with unused diagonal variables allowed. The weight-\(d\) decision predicate isolates precisely the desired permutation or directed-cycle supports. The arithmetic lower bound for Hamiltonian cycle over every field, and for the permanent in characteristic other than two, therefore yields
\[
 \log(s+t+2)+O((t+1)\log(n+2))\ge c(\log n)^{4/3}.
\]
In the fixed-set variant the second term can be replaced by \(O(|J|+\log(n+2))\). At polynomial size some accepting graph path with at most \(n\) positive edge variables must have \(\Omega((\log n)^{1/3})\) distinct offending variables. For a program whose accepting graph paths are all consistent, this path is the feasible accepting path on a minimum witness. The same applies when such a program computes a coherent cut on the literal common witness probe, by fixing the non-edge address inputs before the argument. [Minimum support extraction and graph transfer](minimal-witness-arithmetic-lift.md) · [*VP ≠ VNP over every field*, Theorem 1.1](https://hexagonmath.org/pdf/2611.00954v1#page=2)

Checking only feasible paths is insufficient for the ordinary uncorrected arithmetic recurrence. Take \(f=x\land y\) with an irrelevant input \(z\). On \(z=0\) the program evaluates \(x\land y\). On \(z=1\) query \(z\) again, accept directly on the zero edge, and run \(x\land y\) on the one edge. The program is correct at every Boolean input. On the only minimum witness the accepting path never repeats a positive query. Its ordinary polynomial is
\[
 ((1-z)+z^2)xy+z(1-z),
\]
which has the smaller formal support \(\{z\}\) and an erroneous degree-two contribution \(-z^2\). The extra support arises from an inconsistent accepting graph path. The correction \(T_z\) kills its \(X_zY_z\) term before the negative label substitution.

Jukna's monotone read-\(k\) condition is about the maximum exponent in some arithmetic proof of each prime implicant. Here the budget counts distinct offending query variables on the indicated accepting graph paths, and unique feasibility on the minimum layer supplies the coefficients. [Jukna, *Notes on Boolean Read-k and Multilinear Circuits*](https://arxiv.org/html/2207.08701v3)

Lean verifies the local correction on a monomial, the bounded mixed-difference sum on a path, removal of conflicts, and the corrected path value on Boolean inputs. The size estimate, support-layer transfer and arithmetic lower bound application are written proofs. [Lean source](BranchingWitnessCorrection.lean) · [Axiom audit](branching-witness-correction-audit.log)
