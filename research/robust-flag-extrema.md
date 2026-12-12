# Extremal events and empty intervals under affine exceptions

Let the outer parameter be \(y\) and the ordered local index be \(x\). Work in a fixed carry case and at fixed affine and quadratic clock labels. The baseline set of event indices is a fixed nonempty set
\[
 S=\{x\in A:q(x)=s\},
\]
where \(A\) is an affine space and \(q\) has degree at most two. For \(j=1,\ldots,K\), let the flag at \(x,y\) be
\[
 \chi_j(x,y)=[Lx+Hy=c_j].
\]
The constants \(c_j\) can vary with the carry case. The two linear maps \(L,H\) are common to these flags. Write the physical event set as \(E_y\). Assume \(E_y\subseteq S\), and, on \(S\), assume membership in \(E_y\) is given by a fixed Boolean function of the \(K\) flags that takes the value one when all flags are false.

For fixed \(K\), one can list in polynomial time a constant number of local indices that contains the minimum and the maximum of \(E_y\) for every parameter \(y\) for which \(E_y\) is nonempty. The list depends on \(A,q,s,L\), without any choice of \(y\). For a polynomial collection of such cases, their union gives polynomial candidate lists. This conclusion includes event rules in which an exceptional event uses a positive flag, provided every such event occurs at a baseline event index.

## Extremal indices

Choose free affine coordinates on \(A\) by pivoting the linear equations at the lowest available raw index. Every pivot bit is then determined by higher free coordinates. Thus the numerical order of \(x\) agrees with the lexicographic order from the most significant free coordinate. Order the free axes from least significant to most significant. Restrict \(L\) to their direction vectors.

Choose a constant \(d\) with \(K2^{-d}<1/4\). Let \(p\) be the shortest initial segment of free axes on which this restriction has rank \(d\), if such a segment exists. Fix all free coordinates above the bottom \(p\), so that the resulting \(p\)-face is one consecutive block in the order on \(A\). If \(S\) meets that block, it occupies at least one quarter of it. Indeed \(S\) is the support of the nonzero polynomial \(1+s+q\) on the block. A nonzero polynomial of degree at most two has support density at least \(1/4\), by taking disjoint translates in the directions corresponding to a nonzero monomial of maximum degree and summing the values on each translate. On the same block, for any \(y\), each flag occupies either no points or a fraction \(2^{-d}\). There is therefore a point of \(S\) with all flags false. In particular, \(E_y\) and \(S\) meet exactly the same \(p\)-blocks for every \(y\). The extremal \(p\)-block in either direction is independent of \(y\) and is obtained from the corresponding extremal point of \(S\).

Split this block on its most significant free coordinate. In either half the restriction of \(L\) to the remaining axes has rank \(d-1\), by minimality of \(p\). Partition each half by the value of \(Lx\), obtaining at most \(2^{d-1}\) cells in each half. In a cell all flags are constant once \(y\) is supplied, so all points of \(S\) in the cell are either included or excluded together. List the two extrema of \(S\) on every nonempty cell of the selected block. If \(p\) does not exist, partition the whole of \(A\) by \(Lx\) using its rank less than \(d\). These candidates contain the required extrema.

All the cells are affine. Gaussian elimination followed by substitution into \(q\) tests whether \(S\) meets a cell: a nonconstant Boolean polynomial attains both values, and a constant one gives a direct check. Repeated feasibility with one more high coordinate fixed finds its extrema. The enumeration never lists the individual points of a flag fibre.

## Empty intervals once the low clock is fixed

Consider a collection of cases of the above form on full or clipped local cubes, with their clipped bounds fixed. Decompose fixed numerical bounds into aligned cubes. Affine carry cases can further restrict these cubes. Allow \(A,q,s,L\) and the constants \(c_j\) to vary between cases. Require **the same map \(H\)** on the common outer variables in every flag equation of every case.

If every baseline set \(S\) is empty, the interval has no event for every parameter. Otherwise choose one nonempty case and one point \(x_*\in S\). For an empty interval one of its \(K\) flags must hold at \(x_*\), so
\[
 Hy\in \{c_j+Lx_*:1\le j\le K\}.
\]
Enumerate these at most \(K\) constants as an affine constraint on \(y\). After this single choice the flags in every case are determined by \(x\) alone. To test for an event in a case, enumerate its \(K\) flag bits and apply its finite event rule. Each true flag imposes affine equations. Each false flag is witnessed by a violated row, with polynomially many choices since \(K\) is constant. Decide the remaining affine and one-quadratic feasibility.

There is a complementary low-rank case useful before the low clock is fixed. Suppose the images \(L(x)\) on all cases lie in affine translates of one known subspace \(W\) of constant dimension. Then, over all cases together, only polynomially many values \(c_j+L(x)\) can make any flag true. For each chosen value \(Hy=v\) the \(L\)-profiles are constant-size affine profiles, independent of the quadratic clock. Add a final branch where \(Hy\) avoids the entire list. If the translation vectors are also confined to a constant list, the number of candidate values is constant and avoiding them uses one violated row per candidate. In this branch all flags are false. This observation explains the role of restricting to a bounded number of nearby dyadic bins and carry cases when leaving the outer variables symbolic.

## Use for physical plateau bridges

A virtual width-32 plateau at a flagged address replaces its identically zero coarse feedback slope by a nonzero slope of even parity. The replacement has identical initial and final four feedback samples, and puts every output on one of three canonical tracks. A physical bridge between consecutive ordinary plateau boundaries can be indexed by its first virtual nonidentity bridge. Such an index exists for every nonidentity physical bridge by the no-creation property. In particular no physical event is assigned to a virtual identity index. With at most two consecutive flagged plateaus, this reassignment is a constant-window rule. If no nearby plateau is flagged, the physical and virtual bridges coincide.

Here is the no-creation argument for pure affine local feedback and a strict plateau of length \(R\ge16\). Its clock has the form \(b+a_0r_0+a_1r_1+\beta\cdot v\) in \(u=4v+r\). For the virtual map, take the coarse slope to be the first unit vector if \(\beta\) has odd parity, and the sum of its first two unit vectors if \(\beta\) has even parity. The first and last four clock samples, hence the terminal raw points of the three canonical tracks, agree with the physical map. If \(\beta\ne0\), both actual and virtual maps retire every ideal path whose periodic template agrees at \(v=0\). Both first disagreements have residue zero, and the tested failure is early enough to settle by the last plateau boundary. A first disagreement already within \(v=0\) is shared exactly. So the virtual map agrees with the original map away from the carrier \(\beta=0\). On that carrier the only potential differences are inputs with ideal raw queue and matching periodic template.

Suppose an actual and virtual trajectory have agreed at the preceding boundary on one of the three canonical points of a plateau with phase \(e\). Write \(f=1-e\). The terminal fixed-\(e\), toggling, and fixed-\(f\) tracks have respective control and leading-queue pairs \((e,e),(e,f),(f,f)\). The first has its first three queue bits \(e,e,e\). If the next phase is \(e\), only the first track has the head required for an ideal input, but its third bit differs from the ideal queue \((e,e,f,f)\). If the next phase is \(f\), the fixed-\(e\) track has the wrong first head. The other two tracks can be affected only by entering the ideal queue. In the virtual plateau an affected ideal path first disagrees at residue zero and fails in sign \(f\). The old toggling track then locks to fixed \(e\), and the old fixed-\(f\) track enters the toggling track. Either move changes the ordinal and makes that virtual bridge nonidentity.

Now consider a run of any number of flagged plateaus between ordinary boundaries. If the composite virtual ordinal bridge is identity, every constituent is identity. An ordered map on three ordinals of full rank is identity, and a loss of rank cannot be undone by composition. Start at any common canonical point at the left boundary. A first disagreement between physical and virtual trajectories would require a constituent nonidentity by the preceding argument. Thus physical and virtual endpoints agree for all three initial points and the physical bridge is identity.

After splitting the additions and subtractions of the fixed window offsets by their binary carries, all shifted addresses are the common free high and low addresses with fixed bit flips. A single physical affine carrier therefore has the same linear map on the free high variables throughout. Its low map restricts to the selected affine case. The shifted scalar quadratic values differ by affine forms before the low clock is fixed. After dyadic pinning of the low slopes and offsets and fixing the local affine profile, they give an affine fibre with at most one quadratic condition. These observations give the hypotheses above. In contrast, an abstract flagged scanner may create a bridge event at a virtual identity index, where the stated baseline containment is unavailable.

The extremal and emptiness statements are analytical. They do not depend on the finite physical bridge replay.
