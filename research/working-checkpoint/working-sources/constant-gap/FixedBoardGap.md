# A linear gap from fixed matching boards

For each source length, fix a binary linear code \(G\) of length \(N\) with
relative distance at least \(1/4\). A nonuniform generator matrix is enough.
Its encoding is a polynomial-size XOR circuit. For a fixed-size clique slice
with at least one accepting graph, use one CNF whose satisfying assignments
encode a graph \(x'\), a clique witness, and the word \(Gx'\). The CNF is fixed
before receiving the tested graph \(x\).

Append the indexed clause \((c_i\lor\lnot c_i)\) for every code coordinate,
repeated \(R\) times. Both literal occurrences are marked. If \(L_0\) counts
variables plus original occurrences and \(T=2RN\ge L_0\), the resulting number
of slots \(L\) satisfies \(L\le2T\).

## Exact switch readout

An old left fiber for a marked slot consists of exactly two cycle rows.
The last row in the existing fiber enumeration has a fixed polarity \(p\).
Its switch is in the active phase exactly when the decoded bit equals \(p\).
Both ports of that switch are internal, so trimming keeps both phases.
Each phase contains \(s\) triples, the two phases are disjoint, and a perfect
cover selects the entire phase for its decoded bit.

For a requested input \(x\), give weight 2 to the entire phase for
\((Gx)_i\) at each marked occurrence of \(c_i\). Give weight 1 to the other
phase and all unmarked triples. For a perfect cover encoding \(x'\), the
score is exactly

\[
q+A-2Rs\,d_H(Gx,Gx'),\qquad A=sT,
\]

where \(q=3s\,m_{\rm old}+2L\) is the common matching size. The old board has
\(m_{\rm old}\le6L\le12T\), yielding \(q\le40A\) and
\(|B|\le(6s+1)m_{\rm old}\le84A\). The unweighted board is feasible because
the fixed CNF has an accepting input. It retains degree at most three.

The yes optimum is \(q+A\). For a no input, every accepted \(x'\) differs
from \(x\), giving optimum at most \(q+3A/4\). The threshold \(q+7A/8\)
therefore separates all outputs within additive error \(|B|/1024\).
It also separates two-sided relative error \(1/400\) with respect to the
optimum since the yes optimum is at most \(41A\).

Choose \(h=11+\lfloor\log_2(T+1)\rfloor\). The existing switches satisfy
\(s\le8\cdot2^h\). Since \(672T\le2^h\), the board has
\(|B|\le672T2^h\le2^{2h}\), so its cutoff is at least
\(\lfloor(\log_2|B|)/2\rfloor\). Its size is polynomial in the source length.
The entire weight assignment comes from constants and signed rails of
the computed word \(Gx\), and this preprocessor has polynomial Boolean size.

## Existing gap results and the locality limitation

Dinur's Theorem 1.2 supplies constant soundness for an instance-dependent
constraint system. Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan define
proximity soundness for inputs far from the accepted set. The fixed-code
nearest-codeword problem of Feige and Micciancio is the closest precedent
for preprocessing a fixed combinatorial object and varying only the received
word. The construction above uses distance from the codewords of accepting
inputs and realizes that distance through exact perfect covers.
[Dinur](https://www.cs.umd.edu/users/gasarch/TOPICS/pcp/dinur.pdf)
[Ben-Sasson et al.](https://home.ttic.edu/~prahladh/papers/BGHSV1/BGHSV2006.pdf)
[Feige–Micciancio](https://cseweb.ucsd.edu/~daniele/papers/GapCVPP.pdf)

If the weight assignment is restricted to constants and literals of the
raw source bits, then a constant gap is impossible on any promise with
unboundedly many sensitive coordinates admitting adjacent yes/no inputs.
Changing weights at \(d\) triples changes the optimum by at most \(d\).
A gap of \(\gamma q\) forces each sensitive coordinate to appear in at
least \(\gamma q\) row weights. The degree bound gives \(|B|\le3q\);
with \(b\) sensitive coordinates, \(\gamma\le3/b\). Dense parity
encoding makes each changed source bit change a constant proportion of
the codeword weights.
