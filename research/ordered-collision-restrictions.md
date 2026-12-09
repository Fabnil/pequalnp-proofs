# Width reduction by coloring repeated reads

An ordered program has an input-oblivious schedule of binary queries and fixed instructions on a chain of width \(w\). Each instruction applies a nondecreasing map of the chain, chosen by the queried bit when there is a query. The start state and the terminal acceptance set are fixed. Assume each of the \(n\) variables is queried at most \(R\ge 1\) times. The order of the variables may change arbitrarily with the instruction. Fixed maps can occur at any positions.

## Width reduction with a large free set

For every \(k\ge1\), partition the variables into at most

\[
C=2Rk+1
\]

classes as follows. First remove every query instruction whose two branch maps are both the identity. Two distinct variables conflict if there exist occurrences of the two with fewer than \(k\) distinct query names strictly between them. Fixed instructions do not count toward the separation. Looking in either direction from any one occurrence, at most \(k\) distinct names can participate in such a conflict: after encountering \(k\) distinct names all further occurrences have at least \(k\) intervening names. Thus the conflict graph has maximum degree at most \(2Rk\), and greedy coloring gives the claimed partition.

Select a class \(A\) of size \(m\ge n/C\). Consecutive occurrences of the same live variable in the sequence of live occurrences form a run. A gap between distinct live runs has at least \(k\) distinct variables outside \(A\). Set the outside bits independently and uniformly, so each such gap becomes a fixed product. Call it bad if that fixed product has full rank \(w\). A nondecreasing self-map has full rank exactly when it is the identity. In particular any nonidentity factor guarantees loss of rank in the product. Choose one queried occurrence in the gap from each of \(k\) distinct fixed variables. Each chosen factor is the identity with probability at most \(1/2\), since its two branches were not both identities. As the chosen variables are distinct, the gap is bad with probability at most \(2^{-k}\). The bound holds even when other occurrences inside the gap refer to the same variables.

Delete from \(A\) both names adjacent to each bad gap. The expected number of deleted variables is at most \(2Rm2^{-k}\), since there are at most \(Rm\) gaps. For any outside assignment, fix the deleted variables arbitrarily. In the surviving schedule every gap between distinct live runs contains an original good gap. Indeed, look at the last original kept run in the earlier surviving run. If there is a next surviving run, the outgoing original gap exists, and it had to be good for that earlier variable to survive. Newly fixed maps around the good gap can only maintain or decrease its rank. Two runs with the same name and no other live occurrences between them can be fused, including any fixed maps between the occurrences. This operation does not increase the number of queries of any variable.

When \(w\ge3\), the restricted program has an equivalent ordered program of width at most \(w-1\). The state before the first live run is fixed. At every later run, the state lies in the fixed image of the preceding good separator, of size at most \(w-1\). Encode these images in increasing order and compose each live run with the subsequent separator. Padding layers to width \(w-1\) by duplicating boundary states preserves the order. For a threshold mask the last live run can collapse its output to two ordered states. For an arbitrary mask also fix the name of the last surviving live run. This leaves a fixed postprocessing of the state after the good separator immediately following the final remaining run. Include that fixed postprocessing in the acceptance mask of the reduced program. If no live variable survives, the output is constant.

## Exact modular predicates with unbounded rereads

Let \(k=\lceil\log_2(4R)\rceil\) and \(K=4(2Rk+1)\). Some outside assignment deletes at most half of \(A\), so the number of survivors after the optional last-variable fixing is at least \(m/2-1\). If \(m\ge4\), this is at least \(m/4\ge n/K\). If \(m<4\), then already \(n<K\). Consequently at any width-reduction step with current size at least \(K\), we can keep at least a \(1/K\) fraction of the live variables. The same fixed \(R\) bound holds for every reduced program.

A width-two ordered program has only identity instructions or resets once the input is fixed. The *latest possible reset* either is unconditional, leaving a constant output, or comes from a variable branch that can be fixed to make the output independent of all other variables. If no reset is possible the output is constant. Therefore a width-two ordered program for a nonconstant predicate of weight modulo \(p\) has fewer than \(p\) variables. Indeed if at least \(p\) variables are live, after any one fixing the remaining weights cover all residues, so the function remains nonconstant. Fixing any set of variables merely translates the predicate on residues.

It follows for \(w\ge2\) that any exact program for a fixed nonconstant predicate of weight modulo fixed \(p\ge2\) satisfies

\[
n \le \max(1,p-1)\,K^{w-2}.
\]

To see this, if \(n\) exceeded the right-hand side then the reduction is possible at each step to width two, with more than \(p-1\) bits still unfixed. For \(R\le (\log\log n)^A\), where \(A>0\) is fixed, the width grows as \(\Omega_{p,A}(\log n/\log\log\log n)\). This is stronger in this regime than the \(\Omega(\log n/\log\log n)\) bound using only polynomial horizon. For small fixed \(R\), the polynomial width lower bound from interval extraction remains stronger. [Interval extraction](ordered-mod-bounded-occurrence.md) · [General polynomial horizon](modular-ordered-rank-defect.md)

A length-width tradeoff follows if there are \(T\) variable-query instructions with no given per-variable bound. At least half the variables have occurrence count at most \(R=\lceil 2T/n\rceil\). Fix the others and compose around fixed instructions, preserving the bound on occurrences of the live variables. Thus \(n/2\le(p-1)\,O(R\log(R+1))^{w-2}\). For example for \(w\ge3\), one obtains

\[
T=\Omega_p\!\left(\frac{n\,n^{1/(w-2)}}{1+\log(n^{1/(w-2)})}\right).
\]

For a forced cut label take the canonical suffix classifier, which uses a fixed start and terminal mask. If full product rank is at least \(M-h\) for every input, the suffix can be clamped to width \(2h+1\) by the displacement bound without changing its query schedule. All the statements carry over with \(w\le2h+1\). [Width and defect](ordered-width-and-defect.md)

## Approximate parity

The same reduction preserves a fixed parity prediction advantage. Write \(\delta>0\) for twice that advantage, choosing the orientation of the output to make the signed correlation positive. Use

\[
k=\lceil\log_2(8Rw/\delta)\rceil,\qquad K=4(2Rk+1)
\]

throughout the reductions. For a current class \(A\), an outside assignment removing more than half the variables by the bad-gap rule has probability at most \(4R2^{-k}\le \delta/(2w)\). The conditional signed parity correlation, including the fixed parity of those outside bits, averages to the current correlation. Discarding the exceptional assignments loses at most \(\delta/(2w)\). Thus some remaining outside assignment has conditional signed correlation at least the current correlation minus \(\delta/(2w)\), as long as this lower bound is positive. Fix the bad-endpoint variables and, for arbitrary terminal masks, the last surviving variable if necessary. A further averaging chooses their values with no additional loss in signed correlation, counting the fixed parity sign. Width decreases and the live fraction is still at least \(1/K\) whenever the current size is at least \(K\).

At width two, if at least two variables remain, one branch fixing the latest possible reset gives a constant answer and contributes zero parity correlation on that restricted cube. Induction on the number of variables now gives absolute correlation at most \(2^{1-n}\) on \(n\) live variables. After at most \(w-2\) reductions the retained correlation is at least \(\delta/2\), so

\[
n\le (1+\log_2(2/\delta))K^{w-2}.
\]

At fixed positive advantage and \(R\le(\log\log n)^A\), this again gives \(\Omega_A(\log n/\log\log\log n)\) width, since the conclusion already holds for \(w\ge \log n\) and otherwise \(\log(Rw/\delta)=O_A(\log\log n)\).

## Influence of ordered scans

For a final **threshold** mask there is also a width induction for total influence. Use the same coloring with \(k=\lceil\log_2(Rn^2)\rceil\) and the same count \(C\). For each color and fixed assignment outside it, if every gap is good, the restricted width is at most \(w-1\) without dropping any live variables, because a terminal threshold can be compressed to two ordered outputs. For a color class of size \(m\), the failure probability is at most \(Rm2^{-k}\). Its restricted influence is at most \(m\) even on failures. Summing the expected failure terms over classes costs at most \(Rn^2 2^{-k}\le1\). For width two, order variables by the maximal possible time of a reset associated with each variable. A flip of the variable with the \(j\)-th latest such maximal time cannot change the ending state if any of the preceding \(j-1\) variables realizes its maximal time. Each such event has probability at least one half, independently over those variables. Therefore its influence is bounded by \(2^{-(j-1)}\), and total influence by two. Induction gives

\[
\operatorname{Inf}(f)\le 3(2R\lceil\log_2(Rn^2)\rceil+1)^{w-2}\qquad(w\ge2,\ n\ge2).
\]

For \(R=1\), this yields \(O_w((\log n)^{w-2})\) influence for state-order monotone read-once programs even when \(f\) is not semantically monotone. Steinberger's theorem gives the same exponent for semantically monotone functions and uses equal-spaced classes followed by collision width reduction. The spacing by distinct names here handles repeated input bits. The read-once exponent is sharp for each fixed width. Set \(d=w-1\). For \(d\ge2\), start with an AND of \(b\) independent literals, of probability \(p_1=2^{-b}\) and influence \(2bp_1\). At each intermediate level \(i\) form an AND of \(\lceil b\ln 2/[-\ln(1-p_{i-1})]\rceil\) complements of independent copies. This keeps \(p_i\) between \((1-p_{i-1})2^{-b}\) and \(2^{-b}\), and multiplies the ratio of influence to probability by \(\Theta(b)\). At the last level use \(\lceil\ln 2/[-\ln(1-p_{d-1})]\rceil\) copies instead, so the final probability is bounded away from zero and one and the ratio changes by a constant factor. The resulting influence is \(\Omega_d(b^{d-1})\) on \(\exp(\Theta_d(b))\) leaves. The copy counts have bounded consecutive ratios for fixed \(d\), so unused variables can pad to other input sizes. De Morgan's laws push negations to leaves, and the standard absorbing-state compilation of depth-\(d\) read-once formulas has ordered width \(d+1\). For \(w=2\), a dictator gives constant influence. [Steinberger, Appendix D](https://doi.org/10.1109/CCC.2013.33) · [Doron–Meka–Reingold–Tal–Vadhan, depth-to-width compilation](https://eccc.weizmann.ac.il/report/2021/018/)

## Unary reduction for separate scopes of the state entries

Suppose the output state of instruction \(t\) from a given source state \(a\) depends on a specified support \(S_{t,a}\) of at most \(b\) raw input bits. Different source states of the same instruction may have different supports. Assume every raw variable occurs in at most \(R\) of the support sets across times and states. At every fixed raw input the entire map of instruction \(t\) is still nondecreasing in \(a\). Take \(b\ge1\) as a bound on support size. A depth-\(k\) binary decision tree for this particular output state uses a support of size at most \(2^k-1\), after counting all possible branch locations. This statement uses supports of full next-state values. If the given trees specify one-hot table entries instead, take the union of their supports over possible targets for each source state before applying the support assumptions.

Join two variables when they share any \(S_{t,a}\). Its degree is at most \(R(b-1)\), so some independent set \(I\) contains at least \(n/(1+R(b-1))\) variables. Fixing the other bits gives every source state output a residual controller in \(I\), or makes it constant. A restriction of an exact modular predicate remains a translated modular predicate. For parity prediction, choose the fixed assignment preserving signed correlation after incorporating its parity sign.

Now simulate each restricted instruction by a sequence of unary ordered instructions on a chain of width \(2w\). Split the source states in order into maximal contiguous groups of the same controller, giving constants a separate label. For states with different controllers, the largest possible output of the lower state is at most the smallest possible output of the upper state. Both output choices can occur together because distinct live bits are independent. A constant source output also satisfies that statement when paired with any other controller. If two groups have the same controller, choose a state of a different controller in a group between them. The two inequalities through that intervening state again separate the ranges of the groups. Groups may share boundary output values, which poses no problem.

Use the lower \(w\) positions to store resolved output states and the upper \(w\) to store unresolved source states. Start the instruction with the state encoded in the upper portion. Process source groups in increasing order. Each step leaves all resolved lower positions fixed, moves the current source group into lower positions with the appropriate resolved outputs, and leaves other unresolved positions fixed. We require this behavior only on the active subchain of previously feasible resolved outputs and as-yet unresolved source states. The image ranges are ordered across groups, and the original map on one group is nondecreasing for either branch. Hence every step is nondecreasing on the active subchain and extends to a nondecreasing map on the whole chain by using the preceding active position’s image on any gap and using the first active position’s image before the active subchain. A controlled group uses just its controller bit. A constant group uses a fixed map. At the end a fixed order-preserving map reencodes the lower positions into the upper ones for the next instruction.

For a fixed variable, each controlled group charged to it has a different source state and time at which that variable was in the original support. So the resulting unary program queries it at most \(R\) times. The simulation uses at most \(w+1\) instructions per original instruction and width \(2w\). This recognizes the same function on the surviving variables, exactly. In particular, for \(K=4(2R\lceil\log_2(4R)\rceil+1)\) and exact modular weight, we obtain

\[
\frac{n}{1+(b-1)R}\le(p-1)K^{2w-2}.
\]

The support budget counts occurrences in the actual state-entry descriptions and is stronger than a bound only along the single trajectory taken on each input. If width is first reduced to a band for a forced probe, this reduction can use next-state trees followed by the fixed clamp, so its support budget holds on the band. Per-state scope bounded by \(b=n^\alpha\) for fixed \(\alpha<1\) and scope multiplicity \(R=(\log\log n)^{O(1)}\) still imply a defect lower bound \(\Omega(\log n/\log\log\log n)\) for a forced modular probe.

## One read per bit and every fixed residue predicate

Suppose an ordered read-once program computes a nonconstant predicate \(\varphi\) of Hamming weight with minimal period \(q\ge2\). After \(i\le n-q+2\) reads, every reachable state has a well-defined prefix weight residue modulo \(q\). Indeed two different cyclic rotations of a primitive period of \(\varphi\) have equal Hamming weights and differ in at least two positions. Therefore the rotations differ already on the \(q-1\) consecutive values of a suffix weight between zero and \(q-2\). Two prefixes with different residues reaching the same state would then give a wrong answer on some common suffix.

In each such layer list the residues of reachable states in chain order, retaining one occurrence per consecutive equal-residue run. Let \(\ell_i\) be the length of the resulting word. The zero branch of the next map embeds the current run word as a subsequence of the next run word. The one branch embeds that word with every residue increased by one. Monotonicity preserves order, and two successive unequal residues cannot merge into one equal-residue run. The two embedded words have length \(\ell_i\) and differ, so \(\ell_{i+1}\ge\ell_i+1\). Starting from \(\ell_0=1\) gives width at least \(n-q+3\). Via clamping, an ordered forced probe whose suffix reads each raw variable once requires defect at least \(\lceil(n-q+2)/2\rceil\).

For divisibility by \(q\) and \(n\ge q^2\), the read-once width bound \(n-q+3\) is exact. In the counting scan after \(i\) reads, merge consecutive prefix weights with identical residual truth functions of the remaining count. Shifting a run of consecutive equivalent weights by a new input bit lies within one such run at the next layer, so the program remains ordered. When at least \(q-2\) reads remain, there are at most \(n-q+3\) raw prefix counts. If only \(r\le q-3\) reads remain, each adjacent pair of weights congruent to \(1,2\) modulo \(q\) lies in one constant-zero residual run. Among the \(n-r+1\) weights there are at least \(\lfloor(n-r)/q\rfloor\) such pairs. Thus the number of runs is at most \(n-r+1-\lfloor(n-r)/q\rfloor\le n-q+3\), using \(n\ge q^2\). Pad narrower layers as above. The final mask accepts exactly the weight-zero residues.

For every residue predicate, there is an ordered forced-probe construction with one read per variable in each half and worst defect \(\lceil n/2\rceil\). The suffix is a word of clipped shifts. At odd slot \(i\) shift by \(x_i\), and at even slot shift by \(x_i-1\). Thus its unclipped net shift is \(s=|x|-\lfloor n/2\rfloor\). Prepend the inverse-reverse word. Any difference between two suffix prefix sums has magnitude at most \(\lceil n/2\rceil\) because there are at most that many upward moves and at most that many downward moves. The full word's prefix sums have the same span, as they traverse the suffix prefix sums translated by \(-s\), first backward then forward. On a chain padded on both ends by more than \(2n\), at least \(M-\lceil n/2\rceil\) starting states never clip and give distinct final states, so rank defect is at most \(\lceil n/2\rceil\). For input all ones, the first half shifts down by \(\lceil n/2\rceil\), witnessing that worst defect. Use the allowed start set consisting of possible displacements \(s\) with \(\varphi(s+\lfloor n/2\rfloor)=1\). Use the forbidden terminal set consisting of possible displacements with \(\varphi(s+\lfloor n/2\rfloor)=0\). Padding ensures all allowed starts are returned to themselves and the midpoint state zero follows the unclipped suffix. It is reached from the allowed start \(s\) on a positive input and reaches a forbidden finish on a negative input. Thus every coherent cut gives the required fixed probe value, and the optimal defect to leading order is \(n/2+O_q(1)\).
