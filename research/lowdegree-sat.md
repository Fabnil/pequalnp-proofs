# SAT readout on eight ordered states at joint degree five

For each language in NP there is a uniform family of safe indexed graphs, one graph for each input length, with eight totally ordered states and a binary layer address of polynomial length. Every transition output bit has exact multilinear degree at most five jointly in all layer and state bits over F₂. A single projection from the input bits to layer and state coordinates reads the language from **every** coherent cut of the corresponding graph. A uniform polynomial-time coherent-cut compiler for fixed-width graphs with these restrictions is equivalent to P = NP. A universal polynomial size bound on their nonuniform cuts is equivalent to NP ⊆ P/poly. A related four-state construction for one graph per input reduces the degree to four and establishes the uniform equivalence.

## Polynomial witness test

Fix a polynomial-time witness verifier. For each input length choose a uniformly generated Boolean verifier circuit and put both the witness and all gate values in a field \(w\). Use fan-in two AND, XOR and NOT. For each gate write its local consistency equation as \(P_i(x,w)=0\) over F₂, and include the final acceptance equation. Each \(P_i\) has degree at most two. There exists \(w\) with all equations satisfied exactly when \(x\) belongs to the language. The graph constructor only lists local equations. With one independent challenge bit per equation, write

\[
Q(x,w,r)=\sum_i r_i P_i(x,w).
\]

At fixed \((x,w)\), \(Q\) is zero for every \(r\) exactly when all equations hold, since the cube includes unit challenge vectors. The polynomial \(Q\) has degree at most three. The challenge field runs through its whole cube at each subphase.

## Eight-state construction

Represent a state by \(B,A,L\), with \(B\) the most significant bit. These are the permanent forbidden flag, acceptance bit, and candidate validity bit. Lay out the source layer address as \(x,p,q,w,u,v,r\), most significant field first, and use the entire binary cube of source addresses. Put \(c=u(1+v)\) and \(d=pq(1+v)\). All decoder arithmetic is over F₂:

\[
\begin{aligned}
 B'&=B+d(1+B)A,\\
 A'&=A+c\big[(1+p)AL+(1+p)(1+q)L+(1+p)qA\big]+dA,\\
 L'&=v\big[L+Q(L+q)\big]+(1+v)(u+q+1).
\end{aligned}
\]

The highest-degree terms have degree five, including \(vQ(L+q)\). The representation is polynomial in the source circuit size. All raw states, clock assignments and challenge outcomes obey numerical order. If \(v=1\), the upper bits \(B,A\) stay fixed and the last bit is either unchanged or set to \(q\) within each pair. If \(v=0\) and \(pq=0\), the bit \(B\) stays fixed, \(L'\) is constant, and the new \(A\) is one of \(A,A\lor L,A\land L\). If \(v=0\) and \(pq=1\), the new upper bits are \(B\lor A,0\), and the last bit is constant.

When \(p=0\), the four \((u,v)\) subphases for each \(w\) act as follows.

1. At \(00\), initialize \(L=1+q\).
2. At \(01\), any challenge with \(Q=1\) resets \(L\) to \(q\). The ending value is \(1+q\) exactly if the certificate is valid.
3. At \(10\), apply \(A\lor L\) when \(q=0\) and \(A\land L\) when \(q=1\), and set \(L=q\). Repetitions with \(L=q\) preserve the updated \(A\).
4. At \(11\), keep \(A\) fixed and leave \(L=q\).

Consequently phase \((p,q)=00\) sets \(A\) if there is any valid certificate. Phase \(01\) clears \(A\) if there is any valid certificate. Phase \(10\) preserves \(B,A\). At phase \(11\), the first \(v=0\) letter replaces \(B\) by \(B\lor A\) and clears \(A\). Once set, \(B\) remains set for the whole word.

Take the sole start \((0,0,0)\) and forbid all finishes with \(B=1\). At the end of each input block the actual starting trajectory has \(B=A=0\). For a positive input the first two scans set and then clear \(A\). For a negative input they both leave \(A=0\). The graph is safe. At address \((x,0,1,0,\ldots,0)\), probe state \((0,1,0)\). For positive \(x\) that state lies on the starting trajectory, since the up scan leaves \(L=0\). For negative \(x\) the trajectory from the probe preserves \(A=1\) through the down scan and filler, sets \(B=1\) at phase \(11\), and reaches a forbidden finish. Propagation of cut membership forces each label. In particular, filling the whole live half cannot bypass the negative probe. The address consists of constants and the \(x\) field. The graph depends only on the input length.

For the upper implications, the finite monoid of nondecreasing maps on a fixed chain is aperiodic because iterating any letter stabilizes every orbit. The language of words giving a prescribed product has a fixed star-free expression by Schützenberger's theorem. For a circuit-indexed word its evaluation uses a fixed number of quantifiers over binary split points and polynomial-time atomic letter tests. This computes a reachability cut in PH uniformly in the graph description. Under P = NP it yields a uniform compiler. Under NP ⊆ P/poly it yields polynomial-size cuts by hardwiring the graph into circuits for the tuple language. The degree-five readout gives the reverse implications with SAT. [Schützenberger's aperiodic-monoid theorem](https://www-igm.univ-mlv.fr/~berstel/Mps/Oeuvres-Completes/tome06.pdf#page=58) · [Background for circuit-indexed words](https://doi.org/10.1016/0020-0190(96)00096-8)

## Four-state uniform reduction at degree four

For each hardwired input \(x\), use one graph on four states \((A,L)\) with clock \(q,w,u,v,r\). Use the same \(Q\) and \(c=u(1+v)\), and set

\[
\begin{aligned}
 R &= Q + 1+u+v+qv(1+u),& S &= A+1+u+v,\\
 A'&=A+c\big[L(1+A)+q(A+L)\big],\\
 L'&=L+R(L+S)+(u+v)A(1+L).
\end{aligned}
\]

The joint degree is at most four. When \(u=v\), \(A\) is fixed, \(S=1+A\), and \(L'\) is either unchanged or set to \(1+A\). When \(u\ne v\), the last output is \(A\lor L\) if \(R=0\) and \(A\land L\) if \(R=1\). This follows by expanding at \(S=A,u+v=1\). The first bit is \(A\) in check and one of these two monotone Boolean functions in commit. Both output bits are then monotone in the numerical input order.

At prepare and cleanup \(R=Q+1\). The challenge \(r=0\) forces \(L=1+A\), which remains set throughout that phase. On the up scan with \(q=0\), \(A=0\) is the only relevant case and \(L=1\) means valid. The check phase has \(R=Q\), so a failure sets \(L=0\) permanently within that phase. On the down scan, \(A=1\) is the only relevant case and \(L=0\) means valid. The check phase has \(R=Q+1\), so a failure sets \(L=1\) permanently within that phase. The commit updates \(A\) by OR or AND. Either value of \(R\) fixes the nonqualifying pair \(00\) in the up direction and \(11\) in the down direction. A qualifying commit changes \(A\) on its first repetition and subsequent commits preserve the new \(A\). Thus both scan semantics hold.

Start at \(A=0,L=0\) and forbid \(A=1\) at the final layer. One graph contains only one input block. The actual start returns to \(A=0\), so the graph is safe. State \((1,0)\) at the first layer of its second scan is forced positive or negative by the same propagation arguments. This proves the uniform equivalence at degree four. A nonuniform cut for a particular input graph can specialize to its answer, so this four-state proof only gives the uniform lower implication.

## Scope of checking

Lean exhaustively checks the eight- and four-state local monotonicity for every phase and both challenge values, plus finite preparation, commit and absorption identities. The reduction, composition of scans, description size and complexity transfers are proved in text. [Lean](LowDegreeOrderedCut.lean) · [Axiom audit](lowdegree-cut-audit.log)
