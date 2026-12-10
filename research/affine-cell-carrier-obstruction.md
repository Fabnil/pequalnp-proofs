# An affine rank-four carrier alone does not give a polynomial endpoint compiler

Suppose a compressed clock word is represented by a polynomial-size list of affine cells in its address bits, with a fixed ordered map attached to each cell. This description suffices for an NP-hard trajectory problem on three states, with no quadratic coordinate and no rank-four letter. Four states suffice to add one exact affine carrier on which every map has rank four and outside which every map has rank at most three. Thus a general result for this representation needs more than the rank-carrier promise. This construction leaves open the narrower representation by a constant-size affine profile, one quadratic bit, and one affine membership flag.

## Three states

Use the chain \(0<1<2\), with 0 denoting a permanently accepted candidate, 1 a live candidate, and 2 a failed candidate. Given a 3-CNF formula, high clock bits run through its variable assignments \(a\), and low bits through a padded clause/index field \(j\). For each assignment, let index 0 reset the candidate by \((0,1,1)\). At ordinary indices \(1\le j\le m\), use the identity \((0,1,2)\) if clause \(j\) is true under \(a\), and \((0,2,2)\) otherwise. Index \(m+1\) writes \((0,0,2)\), accepting exactly a still-live candidate. Remaining indices are identities. Choose enough index bits for \(m+2\) positions.

All tables are ordered. At the first layer start at state 1. After the last assignment block the endpoint is 0 if some assignment satisfies the formula, and 2 otherwise. For each clause, fix its index bits and the at most three variable values read by it. This gives at most eight affine cells with the stated fixed map. Repeated variables may make some assignments inconsistent; discard their empty cells. The reset, finalization and padding use \(O(m)\) further affine cells. The address length and description size are polynomial.

On two states every nonidentity ordered map is constant. Determine the last such letter through affine feasibility on intervals and binary search. Thus width three is the minimum width for this NP-hardness with affine-cell input.

## One exact rank-four carrier

Add an extra passive state 3 above all others and extend each old map by \(F(3)=F(2)\). Add one innermost phase bit. On phase zero carry out a table of the original word, and on phase one carry out the identity on four states. The endpoint from initial state 1 is unchanged. Exactly the single affine hyperplane where the new phase is one has rank four. If a carrier of arbitrarily large codimension is desired, add high padding bits \(z\), restrict the real computation and its inserted identities to \(z=0\), and use the ordered map \((0,2,2,2)\) on \(z\ne0\). This map preserves both possible terminal outputs 0 and 2. The cases \(z\ne0\) can be covered by linearly many disjoint affine cells by fixing their first nonzero bit and its preceding zeros. The exact carrier is now \(z=0\) and phase one.

Both arguments use only affine cells and constant-size tables. They do not show hardness for the physical jointly quadratic overwrite model or the representation with a bounded affine profile and one membership flag.
