# A common-row obstruction for the order-five affine plane

**Theorem.** Consider a list of fourteen nonincidence rectangles of $\operatorname{AG}(2,5)$. Two of the slots have shapes $10\times4$ and $10\times5$. The other twelve consist of $f$ rectangles of shape $5\times10$ and $12-f$ of shape $6\times9$. If $f\ge3$, the list cannot cover all nonincidences.

Shape means the exact numbers of rows and columns. Slots may repeat. No maximality, prescribed anchor, or lower bounds on point or line degrees are assumed. In particular the theorem excludes the list with total area $726$ given by $f=3$. It leaves general fourteen-slot covers open. The proof uses two finite checks in [HOnlyPattern.py](HOnlyPattern.py).

## Geometry and the two small shapes

Number the point $(x,y)$ by $5x+y$, the line $y=sx+b$ by $5s+b$, and the line $x=b$ by $25+b$, with coordinates in $\mathbb F_5$. For a point set $X$ write $E(X)$ for all lines avoiding it. A nonincidence rectangle with row set $X$ uses only columns in $E(X)$. Each point lies on six lines and avoids the other 24.

For $r$ points the number of lines met is at least $6r-\binom r2$. A line containing $j>0$ of these points contributes $j-1\le\binom j2$ to the difference between the incidence count and the number of lines met. Equality holds exactly when no three points are collinear. Hence the two small shapes use *all* their exterior lines, and their row sets are arcs. We call these slots fives and sixes.

Write $B,D$ for the row sets of the $10\times4$ and $10\times5$ slots, respectively. We count memberships with multiplicity, so even coincident slots have distinct indices. Suppose the list covers every nonincidence and let $d(p)$ count the slots containing $p$ as a row. Every slot has at most ten columns, so $d(p)\ge3$.

## Which points in the two large slots could have degree three?

The first check concerns arcs through a common point $p$.

* Any two fives through $p$ have a common exterior line.
* If a five and a six through $p$ have disjoint exterior-line sets, the five nonincident lines at $p$ missed by both slots are avoided simultaneously by fewer than ten points.

To verify these claims, translate $p$ to the origin. The script enumerates all sets of five and six points, retaining exactly those having ten and nine exterior lines, respectively. It tests all unordered pairs of fives through the origin, allowing repetition. For each disjoint pair of the second kind, it counts the points avoiding the five missed lines by testing their pencils.

If $p\in B$ and $d(p)=3$, the two other slots must supply twenty columns. They must both be fives with disjoint exterior lines, contradicting the first check. If $p\in D$ and $d(p)=3$, the two other slots must supply nineteen columns. The combination of a five and a six would have to be disjoint in columns, and all ten rows of $D$ would have to avoid the five missed lines. This contradicts the second check. Thus a degree-three point in $D$ requires two fives.

We will use a simple consequence of coverage. If all but one of the slots through $p$ contain another point $q$, only the remaining slot can cover the five lines through $q$ avoiding $p$. Every row of that slot must therefore lie on the line $pq$ with $q$ removed. This allows at most four rows, whereas every slot has at least five.

Consequently each of the two fives at a degree-three point $p\in D$ meets $D$ only at $p$. They cannot serve another such point. Write $\delta$ for the number of degree-three points of $D$. We have $2\delta\le f$. All these points lie outside $B$.

## The twelve small slots are forced into pairs

Set $H=B\cap D$ and $h=|H|$. The total degree excess over three is

$$
\sum_p(d(p)-3)=20+5f+6(12-f)-75=17-f.
$$

Every point of $B\cup D$ except the $\delta$ exceptions uses at least one unit of excess. Thus $h+\delta\ge 3+f$. If $k$ points of $H$ have degree exactly four, the other $h-k$ points there use at least one additional unit each. Hence

$$
17-f\ \ge\ (20-h-\delta)+(h-k),\qquad k+\delta\ge 3+f.
$$

Each degree-four point $p\in H$ uses two small slots. Neither can contain a second point of $H$, by the same five-line argument with the two large slots and one small slot through both points. The $2k$ slots so obtained are all distinct and disjoint from the $2\delta$ exceptional slots. Since $f\ge3$,

$$
12\ge 2(k+\delta)\ge 2(3+f)\ge12.
$$

In particular $f=3$, $\delta\le1$, and every small slot is accounted for. No additional point of $H$ can occur, since none of these slots could contain it. Thus $h=k=6-\delta$, and equality in the excess bound gives every point outside $H$ at most three small memberships.

A point of $H$ is marked when both of its small slots are sixes. The exceptions use $2\delta$ of the three fives. We can therefore choose

$$
h-(3-2\delta)=9-h
$$

marked points, namely four for $h=5$ or three for $h=6$.

## The forced arc pairs leave a line uncovered

At each selected point $p$, let $X,Y$ be its two sixes. We have $X\cap H=Y\cap H=\{p\}$. Every line meeting $H$ is unavailable to both large slots. Hence $E(X)\cup E(Y)$ must contain every line meeting $H$ and avoiding $p$.

The second finite check uses only $H$, the marks, and these conditions. Every tuple of pairs admitted by them has at least one of the following obstructions.

* A point $q$ outside $H$ occurs in at least four chosen slots.
* A point $q$ outside $H$ occurs in exactly three chosen slots, and a line meeting $H$ and avoiding $q$ is absent from all three of their exterior-line sets.

The first contradicts the small membership bound. In the second case the three slots exhaust the small memberships of $q$, and the large slots cannot use the missing line. Both alternatives are impossible.

For completeness of the check, $H$ contains a noncollinear triple. A line has only five points, and all five points of a line have just four exterior lines, too few for $D$. Any ordered noncollinear triple can be sent to points $0,1,5$ by an invertible affine map, since its two difference vectors are a basis. This preserves incidence and all tested conditions. The script adds $h-3$ arbitrary points to this triple, forms every admissible pair at each point, and ranges over all choices of $9-h$ marks and the Cartesian product of their pair lists. It allows repeated slots. The obstruction check counts slot memberships up to four, then checks the union of exterior lines at each point with exactly three memberships.

## Reproduction

Run `python3 HOnlyPattern.py` with Python 3.9 or later. The script uses only the standard library. It first checks the incidence masks against the coordinate formulas. The expected output is

```text
Catalogue: 6600 fives, 1000 sixes
At point 0: 1320 fives, 240 sixes, 240 disjoint five-six column pairs
h = 5 normalized sets 231 with choices 33 obstructed tuples 33855
h = 6 normalized sets 1540 with choices 10 obstructed tuples 1600
```

The two finite claims are executable checks. The counting and normalization arguments above are written proofs.
