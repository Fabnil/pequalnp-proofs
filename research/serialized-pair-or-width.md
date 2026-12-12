# Serializing two binary comparisons costs linear ordered width

For \(N\ge1\), partition a binary word of length \(4N\) into consecutive blocks \((a,b,c,d)\). Accept if and only if every block satisfies
\[
 (a\ne b)\ \lor\ (c\ne d).
\]
Consider a deterministic ordered branching program with one start state. At each position the letters zero and one act by arbitrary nondecreasing maps on a finite numerical chain. The maps may depend on the position, with no degree or periodicity promise. Acceptance is membership in an arbitrary final mask. Every such program has width at least \(2N+1\), and width \(8N+5\) suffices. The lower bound applies to arbitrary independent block bits. It does not apply to a promise correlating the four mark bits.

## Live components

At a fixed layer, a reachable state is dead if the prefix that reaches it admits no accepting completion. It is live otherwise. Reachable prefixes with different acceptance languages of continuations cannot occupy the same physical state. The two types are therefore well-defined on reachable states, and dead states remain dead under either next bit.

A live component is a maximal run of live states in the ordered list of reachable states. Distinct live components are separated by a reachable dead state. For a fixed letter, if each of a collection of input components has a live output, monotonicity and dead preservation place those outputs in distinct output components. If one such input component contains three ordered states whose outputs are live, dead, live, then that component contributes at least two output components.

Use phases zero through three to count the bits already read in a block. At phase one a live state has role 0 or 1, its first bit. At phase two its role is \(S\) if the first comparison already differs and \(T\) if it is equal. At phase three the surviving names are \(S,T_0,T_1\), where \(T_i\) still needs the last bit to differ from \(i\). Each role distinction is genuine with any fixed number of complete blocks still to follow, since some continuation distinguishes the outcomes. At phase three the last letter \(i\) kills exactly \(T_i\).

## Every block adds a component

Let \(n\) be the live component count before a block and \(m\) the count after it. Each of the two phase-one roles occupies at least \(n\) components, by applying its first letter to all prior live components. At phase two, each of \(S,T\) occupies at least \(n\) components. At phase three, each of \(S,T_0,T_1\) occupies at least \(n\) components. In particular \(m\ge n\) by considering the \(S\) components.

Suppose \(m=n\). For final bit \(i\), all phase-three components containing \(S\) or \(T_{1-i}\) give separate live output components. Thus each such union has size at most \(n\). Each of the three role sets already has size at least \(n\), so these sets coincide and consist of exactly \(n\) components. Every phase-three component therefore contains all three roles. No letter before the final bit of a block kills a live state. The component counts from phase zero through phase three are nondecreasing and have equal endpoints, hence they all equal \(n\). Each of these maps carries components to components in their numerical index order, with no split, since it gives an order-preserving bijection on the component indices.

Choose any phase-one component, containing both roles 0 and 1, and choose one state of each role. Reading the second bit zero puts their images in roles \(T,S\); reading one puts their images in roles \(S,T\). Both image pairs lie in the same indexed phase-two component. Hence both orders \(T<S\) and \(S<T\) occur there, possibly on different pairs of states. Reading the third bit \(i\) gives both orders \(T_i<S\) and \(S<T_i\) in the same indexed phase-three component, for each \(i\).

If the last letter \(i\) produces no split, no \(T_i\) state can lie between two states of roles \(S,T_{1-i}\). Thus all \(T_i\) states lie outside the convex hull of those surviving roles. The two orders relative to \(S\) imply that \(T_i\) has states on both sides of that hull. This is impossible for both \(i=0\) and \(i=1\). Some final letter splits a component, giving more than \(n\) live output components and contradicting \(m=n\).

Therefore the number of live components increases by at least one per block. It starts at one, so at the end there are at least \(N+1\). At least \(N\) reachable dead states lie between them. The width is at least \(2N+1\).

## A matching linear construction

Use an ordered list of live components with a dead separator between neighbors and a dead marker at each end. At phase zero, component \(i\) has a single live state \(V_i\). Beginning with one live component, a block transforms \(n\) components into \(n+2\) components.

- The first read bit \(a\) writes its role inside component \(i\). The phase-one order of roles is \(0,1\) for even \(i\) and \(1,0\) for odd \(i\).
- The second read bit \(b\) sends component \(i\) to \(i+b\), with role \(T\) if \(a=b\) and \(S\) otherwise. Phase two orders the roles as \(T,S\) in even components and \(S,T\) in odd components. This order exactly compensates for the role reversal when \(b=1\).
- The third read bit \(c\) sends phase-two component \(i\) to \(i+c\). Role \(T\) becomes \(T_c\), and \(S\) stays \(S\). Phase three orders its three roles as \(T_0,S,T_1\) when the index is even and \(T_1,S,T_0\) when it is odd. Both bit transitions preserve order.
- The last bit \(d\) sends \(S,T_{1-d}\) to the next \(V_i\). It sends the extreme state \(T_d\) to the adjacent dead marker on its side.

During an index shift of \(h\in\{0,1\}\), map the dead marker immediately before component \(i\) to the marker immediately before component \(i+h\), including the last marker. For the first and last steps use shift zero. Hence all dead markers stay dead and every map is ordered on the entire list, including unused role states. Each phase list embeds as an initial segment of one common chain, with unused upper inputs mapped to the largest defined output. The largest list has three live roles and one separator per component, plus one outer marker, and has width at most \(4(1+2N)+1=8N+5\). A final state accepts exactly when it is live.

This is a width statement for a fixed-length word. In particular a single finite ordered monitor repeating four transitions cannot recognize the unbounded block language. The construction imposes no joint degree bound on the position or state maps.
