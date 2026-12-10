# Four states can persist across arbitrarily many genuine doubles

Use the canonical width-32 independent-overwrite update. Let \(R\ge8\) be a power of two, write \(t=RH+u\), and put \(B(t)=E(H)+u_1\), where \(E\) is affine. For example \(E(H)=H_0\) alternates phases, giving an actual doubled run at every plateau boundary. Consider the two jointly quadratic canonical feedbacks
\[
\begin{array}{c|c|c}
 & \text{appended bit} & \text{persistent raw image}\ \hline
\mathrm{I} & 1+u_0+y'_3 & \{3,12,19,28\}\\
\mathrm{II} & 1+u_0+u_1+c'+y'_2+y'_3 & \{1,12,19,30\}
\end{array}
\]
Here \(c'\) and \((y'_1,y'_2,y'_3)\) are the upper output coordinates. Both feedbacks have affine pure local clock.

For a fixed phase \(e\), repeat the four-letter word with signs \(e,e,1-e,1-e\) and the corresponding residue bits. [Lean](AffineLowPersistentDoubles.lean) verifies monotonicity, that each period product stabilizes after two repetitions, and that each phase plateau fixes every point of its displayed persistent image individually. It also verifies that the product of the two opposite-phase plateaus, in either phase order, has exactly the displayed image. Thus after an actual double between complete plateaus the rank is four, and it stays four through any number of further plateaus, including any number of actual doubles. This rules out a uniform bounded-double rank-three claim for the affine-local case.

One can also give the clock arbitrarily high global polar rank by adding a sum of disjoint products of high packet bits supported above any chosen aligned interval of plateaus. On a fixed choice of those upper bits with quadratic value zero, the same arbitrarily long trajectory persists. The finite map claims are checked in Lean. The passage to longer aligned intervals is textual. [Axiom audit](affine-low-persistent-doubles-audit.log)
