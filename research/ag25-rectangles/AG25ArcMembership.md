# Local restrictions around a six-point arc in AG(2,5)

Rows are the 25 points. Columns are the 30 affine lines. A nonincidence rectangle with row set \(R\) can use exactly the columns in \(E(R)\), the lines disjoint from \(R\). All bounds allow arbitrary subsets of these columns. A six-point arc is a set of six points with at most two on any line. It meets 21 lines, since each of its six points is on six lines and each of its 15 pairs accounts for one repeated count. Thus \(|E(A)|=9\).

## A point covered by two or three rectangles

Suppose two row sets \(A,B\) cover all 24 nonincidences at \(p\), and both contain \(p\) and at least one other row. Their intersection is \(\{p\}\), because five lines through any second common point avoid \(p\). For \(a\in A\setminus\{p\}\) and \(b\in B\setminus\{p\}\), the line \(ab\) hits both row sets, so it must pass through \(p\). Fixing one such \(a,b\) in turn shows that all of \(A\cup B\) lies on the same line through \(p\). In particular, a point in a six-point arc has degree at least three in any cover without singleton row sets.

Suppose three row sets \(A,B,C\) cover all nonincidences at \(p\), where each contains \(p\) and \(A\) is a six-point arc. If \(q\in A\cap B\setminus\{p\}\), every other point in \(C\) lies on the line \(pq\). Indeed \(q\notin C\), because then a line through \(q\) avoiding \(p\) hits all three row sets. For any \(r\in C\), the line \(qr\) also hits all three, so it must equal \(pq\). The arc condition then gives \(A\cap C=\{p\}\).

If \(C\) is nonsingleton, \(A\cap B=\{p,q\}\). A third common row would force \(C\) into two distinct lines through \(p\). Furthermore \(B\cap C=\{p\}\), because a line through any \(r\ne p\) in this intersection and an anchor point outside \(pr\) hits all three row sets and avoids \(p\).

For collinear \(C\) of size \(k\), the number of external lines is \(29-5k\). The supporting line is common to all \(k\) pencils, and their other five lines each are pairwise disjoint. Here \(1\le k\le4\) since \(q\) is excluded. Thus the rectangle for \(C\) has at most 42 entries. A point outside \(A\) lies on at most three of \(A\)'s external lines, since at least three lines through it are needed to meet all six anchor points. At most \(3(k-1)\) of the nine columns in \(E(A)\) are lost from \(E(C)\). The full rectangle for \(C\) has at most

\[
k(29-5k)-(9-3(k-1))=15,32,39,36\quad\text{for }k=1,2,3,4,
\]

entries outside the full anchor rectangle. Any smaller column set has at most as many entries outside that full rectangle.

Both bounds are attained by \(p=0,q=1\), with point \((x,y)\) numbered \(5x+y\), and

\[
A=\{0,1,5,6,13,23\},\quad B=\{0,1,12,14,20,21\},\quad C=\{0,2,4\}.
\]

The full rectangles cover all 24 nonincidences at 0. The 42-entry rectangle for \(C\) overlaps the full anchor in three entries. The symbolic proof and witness are in [AG25ArcMembership.lean](AG25ArcMembership.lean).

## Consequences for a 14-rectangle cover

Assume the rectangle for \(A\) is full and every rectangle has at most 54 entries. For every anchor point with a singleton rectangle, charge a loss of 39 from the available 54 entries, because the singleton covers only 15 entries outside the anchor. For every other anchor point of degree three at which a companion shares a second anchor point, charge a loss of 15 to the collinear partner. Each such partner meets the anchor only at its own point, so all charged rectangles are distinct. If \(s\) and \(e\) count these cases, the budget gives \(39s+15e\le14\cdot54-600=156\).

In a cover by 13 six-point arcs and one other row set \(D\), a degree-three anchor point in \(D\) forces \(D\cap A=\{p\}\). A second common point would force the third row set, which is a six-point arc, to be collinear. Thus \(D\) can be one of the three rectangles at at most one degree-three point of any anchor.

## A cover needs at least two rectangles of another shape

**Theorem.** Thirteen rectangles whose row sets are six-point arcs, together with one arbitrary nonincidence rectangle, cannot cover the nonincidence matrix of \(\mathrm{AG}(2,5)\).

We may use all external columns for each of the 13 arc row sets, since enlarging a rectangle preserves coverage. Include repeated arc row sets in all degree counts. Write \(d\) and \(c\) for the number of rows and columns of the last rectangle. Its row set is \(D\). Each point outside \(D\) has arc degree at least three, because two arcs cover at most 18 of its 24 columns. A point of \(D\) also has arc degree at least two when \(d\ge2\), by the two-rectangle obstruction above. There are 78 arc memberships in total.

A point outside \(D\) of arc degree three is called marked. If there are \(L\) such points and every arc contains at most \(t-1\) of them, then \(3L\le13(t-1)\). For \(d\ge2\), the arc degree bounds imply \(L\ge22-2d\). If every point has arc degree at least three, the arc excess \(\sum_p(\deg(p)-3)_+\) is exactly 3 and \(L\ge22-d\).

### The finite calculations

The executable [check_ag25_arc_membership.py](check_ag25_arc_membership.py) uses ordinary integer bit masks. It enumerates the 1000 six-point arcs and checks that they form a single orbit of the affine group. A six-point row set is an arc exactly when it hits 21 lines. The reason is that the total incidence count is 36, and the 15 pairs of points determine 15 lines with multiplicity. A line with \(k\) row points reduces the count of distinct lines by \(k-1\) and contributes \(\binom{k}{2}\) pairs. These are equal precisely for \(k\le2\) on each hit line.

Normalize any chosen anchor arc to \(A\) above. If \(p\) on the anchor is marked, its two other incident arc row sets must be distinct from each other and from \(A\), since two distinct arcs alone cannot cover the 24 columns. The script finds exactly two possible companion pairs at each point of \(A\). For \(t\) marked anchor points, the forced-pattern calculation runs through the \(\binom6t2^t\) choices, each giving a set of distinct forced arcs, including \(A\). At each point \(p\) let \(k_p\) be its number of forced arcs and \(U_p\) its nonincident columns missed by all those arcs. The latter is computed by intersecting their hit-line masks and removing the pencil of \(p\).

- Five marks force \(\sum_p(k_p-3)_+\ge9\), out of 192 patterns.
- With four marks and an arc excess budget of 3, 132 of the 240 patterns already overspend on \(\sum_p(k_p-3)_+\). In every other pattern, any single rectangle that supplies the remaining columns would contain an incident point and line. To check this, a point with \(k_p=3\) and \(U_p\ne\varnothing\) must receive an extra arc or be entirely rescued by the last rectangle. An extra arc costs one unit of remaining excess. The script tries each choice of rows to rescue after spending at most that remaining budget. Their union of required columns must avoid all their pencils. No four-mark pattern satisfies this condition.
- With three marks and the same excess budget, any possible rescue using at most five columns requires exactly five. For each of the 24 surviving rescue choices, precisely eight points avoid all five columns.
- A separate check uses only two arcs through an anchor point. At most six points avoid all of their uncovered columns, for every choice of the second arc.

We also compute a lower bound on the total number of arc memberships forced by a pattern before using the last rectangle. At each point use a baseline of three. If \(k_p\ge2\) and \(U_p\ne\varnothing\), use \(k_p+1\), or \(k_p+2\) if fewer than six rows avoid \(U_p\). In the latter case one further arc cannot cover every uncovered column. With \(k_p\le1\) or empty \(U_p\), use \(\max(3,k_p)\). Three marks force a total demand of at least 85 memberships and four force at least 90.

For points in \(D\), adjust this bound by taking baseline two and removing the last rectangle's columns from \(U_p\). No row can save more than two memberships. Saving two requires \(k_p\ge2\), fewer than six rows avoiding \(U_p\), and the last rectangle covering all of \(U_p\). Its entire row set must then avoid \(U_p\). This limits every saving to one when \(d\ge6\). When \(d=5\), each saving of two determines \(D\) exactly as the five admissible rows. Testing only these determined candidates for each three-mark pattern leaves a minimum total adjusted demand of 79. The computation gives the last rectangle all its external columns for this lower bound.

### Exhausting the cases for the last rectangle

- If the last rectangle has no entries, take \(D\) empty. Then all 25 points have arc degree at least three and at least 22 have degree exactly three. If \(d=1\) or \(2\), at least 18 of the points outside \(D\) have arc degree three and the arc excess is at most six, since only the rows of \(D\) can have a deficit. In each case at least 54 marked memberships force five marks on an anchor, which would require excess at least nine.
- If \(d=3\) or \(4\), then \(L\ge14\) gives four marks on one anchor. Their demand stays above 78 after the last rectangle saves at most \(2d\) memberships.
- If \(d=5\) or \(6\), then \(L\ge10\) gives three marks on one anchor. For \(d=5\), at least one row would have to save two memberships to reduce the demand from 85 to 78, and the candidate calculation rules this out. For \(d=6\), the demand stays at least \(85-6=79\).
- If \(d=7\) or \(8\), no point of \(D\) can have arc degree two, since at most six points avoid all the columns missed by two arcs through their common point. Thus every point has arc degree at least three and the excess is 3. The lower bound \(L\ge22-d\) gives four marks on one anchor. The four-mark rescue check excludes the last rectangle even with an unrestricted column count.
- If \(d\ge9\), then \(c\le5\), since six distinct lines meet at least 17 points. For \(3\le c\le4\), three columns already meet at least 12 points, so \(d\le13\). For \(c=5\), the five lines meet at least 15 points by counting pair intersections, so \(d\le10\). In all these cases \(L\ge22-d\) gives three marks. Their rescue requires five columns with at most eight admissible rows, which is impossible.
- If \(d\ge9\) and \(c=1\) or \(2\), every point still has arc degree at least three. At least 22 points have degree exactly three. Their 66 or more memberships imply that some anchor has degree exactly three at all six of its own points. For this last finite check, allow the last rectangle to remove its one or two columns at *every* point. For each of the \(30+435\) possible removed column sets, choose the two companions at each anchor point. The companions now may leave any uncovered subset of the removed columns. The search discards a partial choice if it gives an anchor point more than three forced arcs, if it is inconsistent with the companions already forced at the current anchor point, or if it needs more than three excess memberships. The last test charges \(k_p-3\) at a point with \(k_p>3\), and one at a point with \(k_p=3\) if some column outside the removed set is uncovered. No choice survives, even with the globally removed columns.

The six-line bound is proved in [ag25-six-lines.md](AG25SixLines.md). The local collinearity and usable-area bounds above are verified in Lean. The mixed-cover theorem uses the written counting argument and the independently reproducible finite calculation. Its full Lean integration remains open.

Run `python3 check_ag25_arc_membership.py` from this directory to reproduce the finite checks.
