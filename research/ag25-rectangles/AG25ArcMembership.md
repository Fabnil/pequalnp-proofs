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
