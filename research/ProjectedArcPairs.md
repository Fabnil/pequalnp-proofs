# Three marked points exclude every mixture of fives and sixes

**Theorem.** Fourteen nonincidence rectangles in $\operatorname{AG}(2,5)$ cannot cover all 600 nonincidences if two have shapes $10\times4$ and $10\times5$ and each of the remaining twelve has shape $5\times10$ or $6\times9$. This includes every mixture of the two small shapes, allowing repeated slots. The argument needs neither maximality nor a prescribed anchor. Other shape lists remain open.

**Extension.** The first large slot may have any row count and
at most four columns. The second may have any row count and at
most four columns, or shape $10\times5$. The same exclusion holds.
For a slot with at most four columns a point of degree three
would require two fives with disjoint column sets, which the
first local check excludes. A point in both distinguished slots
cannot have degree three since the total supply is at most
$4+5+10<24$. The only step using a lower bound on a distinguished
row count is the five-six check for the slot with five columns.
The five-line argument below bounds the row count of a small slot.
The surplus calculation counts only the twelve small slots.
Thus the proof below applies with exactly the same nine-line
padding and the same finite check.

## Counting the available extra memberships

Use the indexing and the first two local checks of [HOnlyPattern.md](HOnlyPattern.md). Write $B,D$ for the row sets of the $10\times4$ and $10\times5$ slots. Let $f$ count the $5\times10$ slots (fives). The other $12-f$ small slots are sixes. Assume coverage and let $d(p)$ count all memberships at $p$. Each point avoids 24 lines and a slot supplies at most ten, so $d(p)\ge3$.

The local checks give $d(p)\ge4$ on $B$. Each degree-three point of $D$ requires two fives, each meeting $D$ only there. Let $\delta$ count these exceptional points. Let $k$ count the degree-four points of $H=B\cap D$. Each uses two small slots meeting $H$ only there. Indeed if one also contained $q\in H$ distinct from $p$, the other would need to supply the five lines through $q$ avoiding $p$, leaving at most four possible rows on $pq$. Thus the $2(k+\delta)$ slots used by these points are distinct, giving $k+\delta\le6$.

At the $k+\delta$ indicated points there are exactly two small memberships. Every other point has at least three, including a point of $H$ of degree at least five. The total number of small memberships is $72-f$. Consequently the total excess beyond three at the other points is

$$
e=(72-f)-2(k+\delta)-3(25-k-\delta)=k+\delta-3-f,\qquad 0\le e\le3-f.
$$

Mark each of the $k$ points whose two small slots are sixes. The exceptions consume $2\delta$ fives, so at least $k-f+2\delta=e+3+\delta\ge3$ points are marked.

## The finite three-point lemma

Choose any three marks $P$. The two large slots together use at most nine lines, all avoiding $P$. Enlarge their union to any nine-element set $E$ of lines avoiding $P$. This is possible since three pencils have union of size at most 18. Each mark $p$ has a pair of sixes meeting $P$ only at $p$. Together their columns must include every line avoiding $p$ outside $E$.

**Lemma.** For every such $P,E$ and choice of pairs there are at least three distinct points $q$ outside $P$ satisfying one of the following conditions.

* At least four of the six chosen slots contain $q$.
* Exactly three contain $q$, and their columns miss some line avoiding $q$ outside $E$.

Each such $q$ needs at least four small memberships. In the second case neither large slot can supply the missed line.

[ProjectedArcPairs.py](ProjectedArcPairs.py) checks the lemma exhaustively. A noncollinear triple is an affine basis, so it suffices to use $\{0,1,5\}$. For a collinear triple normalize its line to $x=0$ and its two omitted points to indices 3 and 4. Any two distinct coordinates can be sent to these values by a map $y\mapsto ay+b$ with $a\ne0$. This leaves $\{0,1,2\}$. Both transformations preserve the conditions of the lemma.

The script enumerates all six-point sets with exactly nine exterior lines. These exhaust the sixes by the incidence count in [HOnlyPattern.md](HOnlyPattern.md). At each mark and for each possible pair, let $U$ be the lines avoiding the mark and missed by both slots. The permitted masks $E$ are exactly the nine-element sets of exterior lines of $P$ containing $U$. The script generates each by adjoining $9-|U|$ other exterior lines. It intersects the three lists of mask keys, tests every tuple of pairs for each common mask, and counts the forced points directly.

## Contradiction

The lemma requires $e\ge3$. Hence $e=3$, $f=0$, $\delta=0$, and $k=6$. All six points are marked. Exactly three points have four small memberships and no point has more. Split the six marks into two disjoint triples and use the lemma on each. Each triple must use at least three slots at each of the same three points. The two collections of slots are disjoint, forcing at least six memberships at a point with only four.

## Reproduction

Run `python3 ProjectedArcPairs.py` with [HOnlyPattern.py](HOnlyPattern.py) in the same directory. This rechecks the incidence masks and both local degree restrictions before the three-point lemma. Only the standard library is required. Expected output follows.

```text
At point 0: 1320 fives, 240 sixes, 240 disjoint five-six column pairs
(0, 1, 2) masks 0 tuples 0 minimum None
(0, 1, 5) masks 301 tuples 726 minimum 3
```

The finite checks use Python. The normalization, counting and contradiction are written proofs.
