# Layered graph invariants and calibrated triples

A layered graph has states \(x\in\{0,1\}^m\) in each layer
\(i=0,\ldots,L\). Ordinary Boolean predicates specify the
allowed starts \(A(x)\), the forbidden finishes \(B(x)\),
and the edges \(E_i(x,y)\) from layer \(i\) to \(i+1\).
A graph cut is a sequence of Boolean functions \(c_i\) such
that \(A\) implies \(c_0=1\), \(B\) implies \(c_L=0\), and
\(E_i(x,y)\) implies \(c_i(x)\le c_{i+1}(y)\).
It is also an inductive invariant for this finite-horizon
safety problem. It exists exactly when no allowed start
reaches a forbidden finish. Forward reachability is the
least such cut. [Finite graph theory](LayeredCutGraph.lean)

## Encoding a layered graph in the cube

Take \(m,L>0\). Use one bank of \(2m\) dual rails for each of
the \(L+1\) layers. A one-hot pair encodes one bit. A
canonical state word \(C_i(x)\) fills all earlier banks,
keeps \(x\) in bank \(i\), and leaves all later banks and
padding empty. At a transition word \(T_i(x,y)\), banks
\(i,i+1\) are both one-hot. The two weights are
\[
s_i=(2i+1)m,\qquad e_i=(2i+2)m.
\]
For arbitrary \(x,y\),
\(C_i(x)\le T_i(x,y)\le C_{i+1}(y)\).
At each weight between \(m\) and \(s_L\), require bank \(j\)
to be one-hot if \(2mj\le |X|\le 2m(j+1)\). This gives one
live bank except at a transition weight, where both are
live. At \(e_i\) require \(E_i\) on their decoded states.
At \(m\) and \(s_L\), apply the start and finish tests.
The target agrees with parity exactly at words passing
the applicable checks.
[Rail layout](LayeredRailGeometry.lean) · [Target checks](LayeredRailTarget.lean)

A graph cut extends to every word of the cube. It accepts
below \(m\), rejects above \(s_L\), and in the band reads
\(c_{\lfloor |X|/(2m)\rfloor}\) on the active bank.
Comparable one-hot banks have equal decoded states.
At a transition edge the later vertex checks the underlying
graph edge with both banks present. The entry and exit
checks give closure at the ends of the band. This proves
closure across all parity edges, including those outside
the selected canonical paths.
[Cut extension](LayeredRailCut.lean)

In the other direction, restrict a cube cut to \(C_i(x)\).
At layer zero set the label to zero when \(A(x)=0\).
At layer \(L\) set it to one when \(B(x)=0\).
A graph edge where these overrides do not already
satisfy the implication gives the two parity paths
\(C_i(x)\to T_i(x,y)\to C_{i+1}(y)\).
The start and finish checks are met whenever the
respective boundary canonical word is needed.
A start word connects to zero, and a finish word
connects to the top. Hence the restriction defines a
graph cut. In particular the construction preserves
and reflects the absence of a full path. Graphs of
depth zero can be given one identity transition if
needed. [Paths at checks](LayeredRailPaths.lean) · [Cut extraction and padding](LayeredRailEmbedding.lean)

## Circuit size in both directions

Write \(N_0=2m(L+1)\). Padding reaches a critical arity
\(N=6(2^t-1)-1\) with \(N\le 2N_0+5\).
With gate counts \(g,h,e\) for the start, finish and each
edge predicate, one shared weight counter gives an ordinary
target of size \(O(N^2+g+h+Le)\).
The lifted cut uses only weight guards and copies of
the original layer circuits with raw decoded input wires.
Restriction to a canonical word uses \(m\) input
complements and shared constants. The boundary override
adds the corresponding endpoint predicate. These
are polynomial operations on ordinary gate lists.
[Target gate budget](LayeredRailTargetCircuits.lean) · [Cut gate budgets](LayeredRailCutCircuits.lean)

At this critical arity a cube cut and an ordinary target
compile to three lists with at most \(t\) NOT gates per
list, at most one error at every word, and all three
correct at zero. Conversely the calibrated triple yields
a critical cut and thus the original graph invariant.
Lean checks explicit gate bounds for the full transfers.
[Calibrated circuit transfers](LayeredRailTriple.lean)

The converse model reduction is direct. A parity target
on \(N\) bits is a graph of depth \(N\) and width \(N\):
an edge at layer \(i\) is an increasing unit cube edge
between parity vertices starting at weight \(i\).
The endpoints are the zero and all-one words.
Its invariant restricts to the cube by choosing the
predicate for \(|X|\). A cube cut supplies the same
predicate on every graph layer. In particular, the
assertion that all polynomial-size ordinary admissible
targets have polynomial-size calibrated triples is
equivalent to the assertion that all safe, circuit-defined
layered graph families of polynomial depth and width have
polynomial-size inductive invariants.
[Converse graph reduction](ParityAsLayeredGraph.lean) · [Edge circuits](ParityLayerGraphCircuits.lean)

## Fixed depth and independent layer separators

At fixed depth, Mundici's H1 suffices for small coherent
cuts by a constant number of midpoint splits. At each
split a prefix path from an accepted lower word and a
suffix path to a rejected upper word on the same state
would contradict the retained invariant. Their witness
relations are disjoint and polynomially checkable. H1
supplies a separator at the middle layer. Repeating a
constant number of times leaves only adjacent layers.
Conversely depth two already encodes an arbitrary
disjoint NP pair. Its first edge checks a witness for the
positive predicate at the shared middle state, and its
second edge checks one for the negative predicate.
A middle-layer invariant is a separator.
[Midpoint invariant](ParityBoundarySplit.lean) · [Schöning and Torán, §1](https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol06451/DagSemProc.06451.3/DagSemProc.06451.3.pdf)

There is a constant-depth example where independent
separators for *every* layer are constants, while the
coherent cut still contains a difficult ordinary
distinguishing problem. Two disjoint translates of the
range of a stretched generator give the endpoint regions.
Two transitions through a shared seed enforce implications
between their neutral copies. Coherence then gives a
distinguisher using one selected layer, even for approximate
cuts measured under a natural distribution on the six edges.
The circuit lower bound in this example is conditional
on the security of the generator.
[Graph application and quantitative bounds](prg-layered-cut.md)
