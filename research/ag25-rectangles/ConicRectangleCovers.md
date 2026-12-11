# Conic rectangles need logarithmic overlap in affine planes

Let \(q\) be an odd prime power. A conic rectangle consists of the affine \(\mathbb F_q\)-points of a nonsingular projective conic, together with a set of affine lines disjoint from those points. Let \(C_q\) denote the minimum number of such rectangles that cover all point–line nonincidences of \(\operatorname{AG}(2,q)\). Then
\[
C_q=\Theta(q\log q),\qquad
C_q\ge \frac{q^2}{q+1}
  \left(\tfrac12\log_2 q-\log_2\log_2 q-O(1)\right).
\]
Every rectangle in this model has at most \(q+1\) rows and at most \(q(q+1)\) columns, so a bound based solely on the area of the largest rectangle gives order \(q\). The logarithmic factor comes from a local obstruction at each point. For \(q=5\), the model includes the [area-54 rectangles from the Desk table](AG25MaximumRectangle.md). The [finite order-five argument](AG25MaximumOnly.md) uses a separate local classification.

## A point covered by too few conics leaves a line uncovered

Fix a point \(p\) and \(k\ge1\) distinct conics \(Q_i=0\) containing it, where \(Q_i\) is a homogeneous quadratic form in three variables. Assume \(q+1>2k^2\). Choose a direction \(v\) on the projective line at infinity outside the following sets.

- The points at infinity on any \(Q_i=0\), at most \(2k\) directions.
- The directions of affine lines tangent over \(\overline{\mathbb F_q}\) to any two of the conics, at most \(4\binom{k}{2}\) directions. Distinct nonsingular conics have distinct nonsingular dual conics, so their common projective tangents are in the intersection of two distinct conics in the dual plane. Bézout gives at most four. [Dolgachev, *Classical Algebraic Geometry*](https://www.math.ucsd.edu/~eizadi/207A-14/CAG.pdf#page=132)

Represent \(v\) by a vector with last coordinate zero. Choose a vector \(w\) independent of \(v\) with last coordinate zero, and choose \(u\) with last coordinate one. The affine lines of direction \(v\) are parametrized by \(u+t w+s v\), with fixed \(t\in\mathbb F_q\) and \(s\) varying in \(\mathbb F_q\). On each such line \(Q_i\) is quadratic in \(s\), with nonzero leading coefficient \(A_i=Q_i(v)\). Its discriminant \(\Delta_i(t)\) is
\[
\Delta_i(t)=-4A_i Q_i\bigl(\pi_i(u)+t\pi_i(w)\bigr),\qquad
\pi_i(x)=x-\frac{\langle x,v\rangle_i}{A_i}v,
\]
where \(\langle\cdot,\cdot\rangle_i\) is the symmetric bilinear form of \(Q_i\).

The vectors \(\pi_i(u),\pi_i(w)\) form a basis of \(v^\perp\) for this bilinear form. The restriction of \(Q_i\) to \(v^\perp\) is nondegenerate since the entire form is nondegenerate and \(A_i\ne0\). The displayed polynomial thus has degree one or two with simple roots over the algebraic closure. Distinct \(\Delta_i,\Delta_j\) have disjoint root sets: a common root would give an affine common tangent in the direction we excluded. For every nonempty \(I\subseteq\{1,\ldots,k\}\) the product \(\prod_{i\in I}\Delta_i\) is squarefree of positive degree at most \(2|I|\).

Let \(\chi\) be the quadratic character, with \(\chi(0)=0\). At intercepts outside the zeros of the discriminants, the indicator of a secant to every conic equals
\[
2^{-k}\prod_i(1+\chi(\Delta_i(t))).
\]
On expanding and summing, the constant term gives \(q/2^k\). Weil's character-sum bound controls each nonempty \(I\) by \((2|I|-1)\sqrt q\) in absolute value. Each of at most \(2k\) zero intercepts can contribute at most one to the product expression. Excluding those and the single line through \(p\) leaves at least
\[
\frac q{2^k} - (k-1+2^{-k})\sqrt q - 2k - 1
\]
common secants avoiding \(p\). [Szabó, notes on pseudo-random graphs, Theorem 5](https://page.mi.fu-berlin.de/szabo/PDF/SubgraphsPNG.pdf#page=35)

For \(k\le\lfloor\tfrac12\log_2 q-\log_2\log_2 q\rfloor\) and sufficiently large \(q\), the direction condition holds and this lower bound is positive. Such a common secant misses the point \(p\) and meets every conic among the \(k\), so no one of their rectangles covers that nonincidence. Conics avoiding \(p\) cannot cover it either. Repetitions of a conic can be discarded for this argument. Every point in a cover must therefore belong to more than \(\lfloor\tfrac12\log_2 q-\log_2\log_2 q\rfloor\) conic rows. Each conic supplies at most \(q+1\) memberships, as is seen by counting lines through one of its points and separating the tangent. Summing over the \(q^2\) points proves the lower bound.

## Matching order by randomized covers

Use the affine images of the parabola \(y=x^2\), with every exterior affine line as a column. The parabola has \(q\) rows and \(q(q-1)/2\) exterior columns. Each nonvertical slope has \((q-1)/2\) exterior lines because varying the intercept ranges over every discriminant, and each vertical line meets the parabola.

The affine group acts transitively on the \(q^2(q^2-1)\) nonincident point–line pairs. One uniformly random affine image therefore covers any fixed pair with probability \(1/(2(q+1))\), the area of the rectangle divided by the total number of pairs. The union bound on uncovered pairs gives a cover with at most
\[
\left\lceil 2(q+1)\bigl(\ln(q^2(q^2-1))+1\bigr)\right\rceil
\]
rectangles. This is an existence bound for full-conic row sets. The deletion bound below also allows extra exterior columns when sufficiently few points of each conic are omitted.

## Covers using only affine ovals

An affine oval is the full point set of a nonsingular conic disjoint from the projective line at infinity. Restricting all rows to affine ovals preserves the lower bound and still gives a cover with at most \((4+o(1))q\log_2 q\) rectangles.

Identify the affine plane with \(\mathbb F_{q^2}\) as a two-dimensional vector space over \(\mathbb F_q\). The \(q-1\) nonzero fibers \(N(z)=c\) of \(N(z)=z^{q+1}\) partition all points except the origin. Each fiber is an affine oval of size \(q+1\). For example, if \(\delta\) is a nonsquare and \(z=x+y\sqrt\delta\), the homogeneous equation is \(x^2-\delta y^2=ch^2\). It is nonsingular for \(c\ne 0\), and \(h=0\) has no projective solutions over \(\mathbb F_q\). The fiber size follows from the surjectivity of the norm on the multiplicative group.

Each oval has \(\binom{q+1}{2}\) secants, since every pair of points gives a distinct secant and each line meets the oval in at most two points. There are \((q+1)^2\) point–line incidences with the oval, so the number of lines missing it is
\[
q(q+1)-(q+1)^2+\binom{q+1}{2}=\frac{(q+1)(q-2)}2.
\]
One round applies a uniform affine transformation to the entire family of norm circles and uses the exterior lines as the columns. The row sets in a round are disjoint, so the rectangles in one round cover exactly \((q-1)(q+1)^2(q-2)/2\) nonincidences. Transitivity on nonincidences gives probability
\[
\pi_q=\frac{(q-1)(q+1)^2(q-2)}{2q^2(q^2-1)}
      =\frac12-\frac1{2q}-\frac1{q^2}
\]
for a given pair to be covered in a round. The union bound over \(q^2(q^2-1)\) pairs after
\[
\left\lceil\frac{\ln(q^2(q^2-1))+1}{-\ln(1-\pi_q)}\right\rceil
\]
independent rounds proves the claim. Each round contributes \(q-1\) rectangles.

## Rows missing up to \(q^\beta\) points of a conic

Fix \(0\le\beta<1\). Each row set may omit up to \(\lfloor q^\beta\rfloor\) points from its containing nonsingular conic. The minimum cover size is still \(\Theta(q\log q)\), with lower bound
\[
\frac{q^2}{q+1}
\left(\min\{\tfrac12,1-\beta\}\log_2 q-\log_2\log_2 q-O(1)\right).
\]

For a point \(p\) in \(k\) row sets, let \(j\le k\) be the number of distinct containing conics for those rows. Apply the common-secant argument to these \(j\) conics. For each row, a candidate secant fails to hit the row only if both of its points on the corresponding conic were omitted. The lines in the chosen parallel class are disjoint, and each omitted point belongs to at most one of them. A row with \(D\) omissions can therefore exclude at most \(\lfloor D/2\rfloor\) candidates. The character-sum argument uses the deduplicated conics, while this deletion count includes all \(k\) row sets, even when several lie on one conic. For \(k\ge 1\), a lower bound on common secants avoiding \(p\) and meeting every row is
\[
\frac{q}{2^k}-k\sqrt q-2k-1-\frac{k q^\beta}{2}.
\]
This is positive for large \(q\) and \(k\le\lfloor\min\{\tfrac12,1-\beta\}\log_2 q-\log_2\log_2 q-2\rfloor\). The leading term is at least \(4\log_2 q\cdot q^{\max\{\tfrac12,\beta\}}\), and the bound on excluded directions also holds at this \(k\). For \(k=0\), any line missing \(p\) suffices. The cover contradiction and double count give the lower bound. The affine-oval upper bound applies since rows may omit zero points.

The auxiliary Lean declaration [common_hit_forces_cover_size](ConicCoverCounting.lean) checks the implication from a common hit for every low-membership point to the corresponding lower bound on the number of rectangles. The affine geometry and character-sum estimate are inputs to that implication and appear in the textual proof.

The general-\(q\) proof above uses Bézout and Weil as literature inputs and is written in prose.
