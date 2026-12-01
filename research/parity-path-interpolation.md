# Coherent parity-layer cuts and the length of resolution proofs

Fix \(t>0\), \(K=2^t-1\), \(N=6K-1\), and an ordinary gate list of
size \(g\) for \(f:\{0,1\}^N\to\{0,1\}\), with \(f(0)=1\). A
parity vertex \(X\) satisfies \(f(X)=1\) at even weight and
\(f(X)=0\) at odd weight. The parity graph has an edge \(X\to Y\)
between two parity vertices when \(Y\) adds one bit to \(X\).
A critical cut accepts zero, rejects the all-one word and is
forward closed on these edges. A complete parity path amounts
to \(3K\) ordered drops, since that many drops use all \(N\)
strict increases in weight. Thus an admissible target admits a
critical cut. [Parity paths](CriticalParityPath.lean) · [Calibrated feasibility](PromisedThirdCompiler.lean)

## Circuit size and coherent layer predicates

A calibrated triple with at most \(s\) gates and \(t\) NOT gates
per sample yields an ordinary critical cut circuit of size
\(O((N+1)^2(s+N+1))\). Let \(A(X)\) be the sum of the three actual
NOT transcript ranks and \(R(X)=\max(0,A(X)-1)\). At least one
sample correctly sees any target drop, so \(A\) rises by one.
At least two samples correctly see any drop starting at zero,
so \(A(Y)\ge2\) at every false \(Y\). Therefore \(R\) strictly
rises on all drops and is bounded by \(3K-1\). If \(f(1^N)=0\),
the cut is
\[
c(X)=[\,|X|+1\le 2R(X)+f(X)\,].
\]
Along parity edges the score on the right increases by at least
one. At the top the score is at most \(6K-2\), so the cut rejects
it. When \(f(1^N)=1\), the top is outside the odd parity layer
and the simple cut \([|X|<N]\) suffices. All ranks and the majority
output are computed by explicit ordinary circuits from the three
lists. At the gate-list level one can share the three evaluations and
use binary popcount followed by a comparison, which costs \(O(s+N)\)
gates. A tree of carry adders computes popcount with linear total size
because level \(j\) has \(O(N/2^j)\) adders of width \(O(j)\).
[Lean extraction](CalibratedTripleCut.lean)

Conversely an ordinary \(h\)-gate critical cut supplies a triple.
The score at a parity vertex is \(|X|+1\) inside the cut and
\(\max(0,|X|-1)\) outside it. Its value is \(|X|\) at all other
vertices. The score is monotone and has parity \(f\). From the
ordinary circuits for \(f\) and \(c\) its thresholds compile on
width-one weight bands. At most
\[
\operatorname{tripleRankRoundGateBudget}
 \bigl(K,\operatorname{bandGateBudget}
 (N,1,\operatorname{criticalCutThresholdBudget}(N,g,h))\bigr)
\]
gates suffice for each list. In particular, a sequence of ordinary
predicates \(I_i\) on the weight-\(i\) layers suffices if it accepts
zero at \(i=0\), rejects the top at \(i=N\), and
\(I_i(X)\land(X\to Y)\) implies \(I_{i+1}(Y)\) on every adjacent
pair of layers. Define \(c(X)=I_{|X|}(X)\). Conversely the
restriction of one critical cut to each layer gives such a
sequence. Thus small triples and small coherent layer predicates
are polynomially equivalent at the critical arity.
[Lean cut equivalence](ParityCutEquivalence.lean) · [Lean circuit budgets](ParityLayerCut.lean) · [Score thresholds](CriticalScoreCompiler.lean)

## A single resolution refutation supplies all the layers

For each \(i=1,\ldots,N\) use a block \(E_i(X_{i-1},X_i,U_i)\)
expressing an edge between the two named states. Require one
coordinate to increase, no coordinate to decrease, and the two
labels to equal their parity values at levels \(i-1,i\).
Local auxiliary variables \(U_i\) are fresh. Include the zero and
all-one unit clauses in the first and last blocks. The levels of
the states are forced by the unit increases. The ordinary edges
and gates admit a bounded-width CNF of \(O(N(N+g))\) clauses.
In particular, the exactly-one test for the changes uses their
prefix OR plus the prohibition on a new change after the prefix
has become true. This CNF is unsatisfiable on admissible targets.

Take a single resolution DAG refuting all blocks. Assign every
axiom occurrence to its input block. At the split after block \(i\),
write \(A_i=\bigcup_{j\le i}E_j\) and \(B_i=\bigcup_{j>i}E_j\).
For each clause \(C\) of the refutation, form the McMillan gate
\(J_i(C)\). A prefix axiom gives the disjunction of its shared
literals, and a suffix axiom gives true. A resolution node uses OR
at a pivot local to the prefix and AND at any other pivot. Its
inputs are the two premise gates. Every label is supported on the
shared variables, which belong to \(X_i\).
[McMillan's resolution interpolation](https://lara.epfl.ch/w/_media/fv19/mcmillan2003_chapter_interpolationandsat-basedmodel.pdf) · [Path interpolation](https://arxiv.org/abs/1212.4650)

Use the same DAG at the next split. Let \(\Delta_i\) be the
variables becoming local to the prefix when \(E_{i+1}\) is moved.
For each \(C\),
\[
E_{i+1}\models J_i(C)\ \Longrightarrow\
             J_{i+1}(C)\ \lor\ \bigvee(C|_{\Delta_i}).
\]
A prefix axiom can only lose shared literals in \(\Delta_i\).
For a moved axiom the two disjuncts exhaust its literals, and
unchanged suffix axioms keep their true label. At a resolution
pivot outside \(\Delta_i\), the connective stays fixed and both
premise tails projected to \(\Delta_i\) lie in the projected
resolvent. At a pivot in \(\Delta_i\), the old connective is AND
and the new connective is OR. If the projected resolvent is
false, choose the premise whose pivot literal is false. Its old
label is true, so its new label is true by induction. The empty
clause gives \(I_i(X_i)=J_i(\varnothing)\) with no residual
disjunction. The first split has only suffix axioms, so \(I_0=1\).
The final split has no shared variables, all its axioms give
false and all its pivots are local to the prefix, so \(I_N=0\).
This gives the required coherent predicates.

For a refutation with \(L\) lines and width-three axioms,
\(I_i\) has at most \(5L\) ordinary gates. Each axiom costs at
most three negations and two OR gates, and resolution uses one
gate with the existing parents as inputs. The ordinary layer
multiplexer costs \(O(NL+N^3)\) even when the weight comparisons
are written separately. Thus each sample compiled from the
refutation has
\[
O(N^5+N^2g+N^3 L)
\]
gates. All steps write topological gate lists in polynomial time
given the proof. A superpolynomial lower bound for the triple
on a family of ordinary polynomial-size sources would force
superpolynomial resolution refutations for these path formulas.
Lean verifies the fixed-tape extraction and explicit gate bounds for
any bounded-width encoding with the stated variable scoping and
edge extensions. The CNF constructions and lower bound below
give applications of those finite results.
[Lean refutation theorem](ParityPathResolution.lean) · [Coherence lemma](ResolutionInterpolationTape.lean)

## Exponentially long refutations with small triples

There is an explicit path encoding with exponential resolution
length even when the triple has polynomial size. Take
\(f=\operatorname{pairParity}(p,V,W)\) with \(V(z,u)=G(u)\) and
\(W\equiv1\), where \(G\) is an unsatisfiable bounded-width Tseitin
CNF on \(m\) variables with exponential resolution length. Choose
critical arity \(N=6m+p=6K-1=O(m)\). Since \(G\) has no witness,
\(f\) agrees with the target for \(V\equiv0,W\equiv1\). The constant
separator gives a polynomial-size cut and triple.
[Pair parity](CriticalPairPaths.lean) · [Cut from a separator](CriticalPairTransfer.lean) · [Tseitin resolution lower bounds](https://people.inf.ethz.ch/emo/SatSem05/Papers/BensassonWidgerson01.pdf)

Use the same local ascent blocks. In place of ordinary label gate
copies, encode the parity conditions directly at the specified
layers. The data rails are one-hot from weights \(2m\) through
\(4m\). Require the left witness rails to be one-hot at \(2m\)
and write \(G\) directly on their true ports there. Require the
right witness rails to be one-hot at \(4m\). These are exactly the
checks made by pair parity on a full path. The formula is an
explicit bounded-width CNF with \(O(N^2+|G|)\) clauses.

Apply a signed literal substitution using a symbolic path. First
set the rails of a fixed data word, one at a time. Next, at step
\(m+j\) put the \(j\)-th left witness rail pair in the state
\((\neg u_j,u_j)\). At step \(2m+j\) fill that pair to \((1,1)\).
In the next \(m\) steps set the rails of a fixed right witness.
Finally fill all remaining rails and padding, one at a time.
Every state variable in this path becomes a constant or one
literal. Every change flag and prefix OR in a step also becomes
a constant or one literal. During a symbolic pair update only two
change flags can be nonzero and they are complementary. The
prefix OR is zero before both, the first literal between them
and one after both. Therefore every structural clause becomes
a tautology, while the copies of \(G\)'s clauses become \(G\)
itself.

Such a substitution preserves the resolution length bound. For
each nontautological image of a proof line keep a derived
subclause of that image. A constant pivot lets one use the
surviving premise. For a literal pivot and a tautological image
of a premise, the opposite pivot literal lies in the image of
the resolvent and the other premise suffices. If both retained
premises have their pivot literals, resolve them. Otherwise
reuse the premise whose retained subclause lacks its pivot.
The empty clause remains empty. Any refutation of this explicit
path encoding therefore has at least the resolution length of
\(G\), namely \(2^{\Omega(N)}\). The encoding determines this
proof bound. The circuit-size question concerns the Boolean
function and coherent cuts, so a resolution length lower bound
alone gives no circuit lower bound here.
