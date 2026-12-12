# A shared one-flag clock forcing every NP verifier outcome

For any language \(L\) in \(\mathsf{NP}\), there is one polynomially described safe ordered graph for each input length \(n\). Its physical chain has six valid states, every letter has rank at most four, and its clock uses four affine profile bits, one scalar quadratic and membership in one affine subspace. The label of every coherent cut at the designated probe for \(X\in\{0,1\}^n\) equals \([X\in L]\). The probe keeps all non-input address bits fixed. The graph description has polynomial size in \(n\) and is constructed deterministically in polynomial time.

## One common list of affine tests

Use a uniform Boolean verifier circuit in the input \(X\) and a polynomial-length witness. Include the witness and one bit for each internal wire in an assignment \(a\). Constrain each AND gate \(z=xy\) by
\[
 (x\lor\neg z)\ \land\ (\neg x\lor(1+y+z)).
\]
If \(x=0\), the first test forces \(z=0\). If \(x=1\), the second forces \(z=y\). The additions in each operand are over \(\mathbb F_2\). A NOT gate, an output pinned to one or an equality of wires uses one affine equation, expressible as an OR with two identical affine operands. Primary input wires can be the coordinates of \(X\) themselves. This gives a single list \((\ell^1_j(X,a),\ell^2_j(X,a))_{j<m}\) of affine pairs. For every \(X\), some \(a\) satisfies all their ORs exactly when \(X\in L\).

Use the [five-state scanner for affine pairs](affine-flag-three-colourability.md) on that list. In order from most significant to least significant, its clock fields are \((a,g,x,z,h,y)\), where \(x,y\) each have \(m\) bits. The affine carrier equations are \(x_j+y_j+\ell^2_j(X,a)=0\), with \(x_0\) most significant in its own field and \(y_0\) least significant in its field. The scalar colour is
\[
 Q=z+\sum_{j=0}^{m-1}(\ell^1_j(X,a)+\ell^1_{j-1}(X,a))y_j,\qquad \ell^1_{-1}=0 .
\]
The scanner starts at state 2, fixes 0 throughout, and ends at 0 if there is a satisfying assignment and 4 otherwise. Each letter has rank at most three. These formulas use the same matrices for every \(X\).

## A safe block for each input

Adjoin the bottom state \(\bot<0\), fixed by every letter. Give each \(X\) four successive stages selected by two binary address bits. Each stage has a full clock of the scanner's length.

1. Run the scanner as given.
2. Apply the map \(D\) sending each state in \(\{0,1,2,3\}\) to 2 and fixing 4 and \(\bot\).
3. Run the same scanner word with all its tables conjugated by \(i\mapsto4-i\) on \(\{0,1,2,3,4\}\). Fix \(\bot\) as before.
4. Apply the map \(E\) sending \(\bot,0\) to \(\bot\) and \(1,2,3,4\) to 2.

Stages two and four repeat idempotent maps. All stage maps are ordered. Rank is at most four since the scanner had rank at most three before adding \(\bot\). The only ordinary affine profile bits needed are \(g,h\) and the two stage bits. The scalar \(Q\) and the affine carrier remain unchanged across stages. The high field \(X\) selects a block, so all \(2^n\) blocks form one graph. Its start state is 2 and its single forbidden terminal state is \(\bot\).

The reflected scanner fixes 4, and from 2 it ends at 4 if \(X\in L\) and 0 otherwise. For a positive input the ordinary scanner takes 2 to 0, then \(D\) returns 0 to 2 and the reflected scanner takes it to 4. For a negative input the ordinary scanner takes 2 to 4, which \(D\) and the reflected scanner both fix. In either case \(E\) returns the true trajectory to 2. Thus all blocks start at 2, and the global graph is safe.

The probe is state 0 at the first layer of stage two in the \(X\)-block. For a positive input it is reached by the true trajectory. For a negative input its suffix within the block goes through 2 and 0 to \(\bot\), which persists to the global forbidden layer. Forward closure and terminal rejection therefore give the claimed forced cut bit. No monotonicity assumption on the cut labels is needed. The description length counts the affine and quadratic coefficient lists and binary addresses. The address of the probe is the concatenation of \(X\), the stage-two bits and a zero inner clock.

Consequently, a deterministic polynomial-time evaluator for arbitrary coherent cuts of these safe graphs would decide every language in \(\mathsf{NP}\) in polynomial time. If each shared graph had a cut given by a circuit of size polynomial in the description, the probes would yield \(\mathsf{NP}\subseteq\mathsf{P}/\mathrm{poly}\). The construction concerns this affine-flag clock model. The width-32 independent-overwrite decoder imposes additional restrictions on its physical letters and its canonical tracks.

[Lean](SharedAffineFlagCut.lean) checks the order, idempotence and endpoint implications of the added routing stages. The uniform gate encoding and the shared graph proof are textual. [Axiom audit](shared-affine-flag-cut-audit.log)
