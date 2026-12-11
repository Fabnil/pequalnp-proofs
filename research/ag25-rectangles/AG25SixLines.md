# Six-line union bound in the affine plane of order five

Any six distinct lines in \(\operatorname{AG}(2,5)\) meet at least seventeen points. Consequently the non-incidence table has no all-zero rectangle with nine rows and six columns.

For each point \(p\) on the union, write \(m_p\) for the number of selected lines through it. Each line has five points. If \(t\) is the number of unordered parallel pairs, each of the other \(15-t\) unordered pairs meets once. Thus the union size is

\[
30-(15-t) + \sum_{p:\,m_p\ge 1}\binom{m_p-1}{2}.
\]

Indeed \(m-\binom m2+\binom{m-1}2=1\) for \(m\ge1\). The bound follows immediately when \(t\ge2\).

## Exactly one parallel pair

Make that pair the vertical lines \(x=0,1\) by an affine change of coordinates. Suppose there is no triple point. The other four lines have distinct finite slopes. Their six pairwise crossings occur in the three other vertical columns, with at most two disjoint crossings in a column. Hence each of those columns realizes one of the three perfect matchings of the four lines.

In the dual coordinates \((m,b)\) for a line \(y=mx+b\), two primal crossings have the same \(x\)-coordinate exactly when the corresponding dual difference vectors are parallel. There is no collinear triple of dual points, since the slopes are distinct and such a triple would give a triple crossing in the primal plane. After translating, write the first three dual points as \(0,u,v\) with \(u,v\) independent. Parallelism for the matchings \(12\mid34\) and \(13\mid24\) forces the fourth dual point to be \(u+v\). The matching \(14\mid23\) would make \(u+v\) parallel to \(v-u\), impossible in characteristic five. Therefore there is a triple point and the correction term in the union formula is at least one.

## No parallel pairs

Make the unique vertical line \(x=0\). The remaining five lines have the five finite slopes, so their ten mutual crossings are divided among the five vertical columns. Suppose the correction term in the union formula is at most one. Then there is at most one triple point and no point of higher multiplicity.

If there is a triple point on the selected vertical line, only one pair of finite-slope lines crosses at \(x=0\). Each of the four other columns contributes at most two pairs, as none has a triple. This accounts for at most nine of the ten crossings. With no triple on the selected vertical line, the five values at \(x=0\) are distinct. At the other four columns the maximum pair counts are \(2,2,2,4\), where four pairs are possible only in the column of a triple of finite-slope lines. To account for all ten pairs, that exceptional column must have multiplicities \(3+2\) at two distinct heights \(a,b\).

The sum of the five line heights in any column is zero in \(\mathbb F_5\). The intercepts form a permutation of the field because the heights at \(x=0\) are distinct, and the five slopes also sum to zero. But in the exceptional column the sum is \(3a+2b=3(a-b)\ne0\), a contradiction. Hence the correction term is at least two.

## Posted indexing and sharpness

Number the points by \(5x+y\), with \(x,y\in\{0,1,2,3,4\}\). Column \(5m+b<25\) represents \(y=mx+b\), with arithmetic in \(\mathbb F_5\). Column \(25+c\) represents \(x=c\).

The bound is attained by columns \(0,1,5,6,13,23\), leaving exactly rows \(2,4,8,9,14,17,22,23\) uncovered. These six lines consist of two horizontal lines, two slope-one lines and two further lines of slopes two and four. There are two parallel pairs and no triple point.
