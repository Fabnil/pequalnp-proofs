# Polynomial trajectories with a nonspanning cubic retention guard

Fix an odd prime \(p\). An ordered word on the numerical chain of \(s\)-bit states is specified by \(s\) explicit joint cubics in the \(m\) binary clock bits \(t\) and the raw state bits \(x\). Every clock is legal. The decoder is Boolean and nondecreasing at each clock. It is triangular, so row \(j\) reads only \(t,x_1,\ldots,x_j\) in decreasing state significance. Write \(A_j\) for its own-bit derivative, the value at \(x_j=1\) minus the value at \(x_j=0\). Order gives \(A_j\in\{0,1\}\). At \(A_j=1\) the row copies \(x_j\), and at \(A_j=0\) it reads only earlier bits.

Suppose \(i\) is the last row with any state dependence in \(A_i\). Let \(b\) be the least significant state bit in its support, and suppose the coefficient of \(x_ax_b\) in \(A_i\) is nonzero for some \(a<b\). For an upper raw state \(u\) through \(a\), define
\[
G(t,u)=1\quad\Longleftrightarrow\quad
\forall (x_{a+1},\ldots,x_{b-1})\ \exists x_b\in\{0,1\},\quad
A_i(t,u,x_{a+1},\ldots,x_b)=1.
\]
For an arbitrary supplied interval and start state, one can decide in deterministic polynomial time whether its prefix trajectory through \(a\) stays in \(G=1\), and, in that case, compute the exact endpoint. In particular, for \(a=b-1\) the predicate \(G\) is identically true, so the algorithm works on every interval and state. No bound on letter fibres, full product rank, or the affine codimension of the guard is a hypothesis. There need not be a constant letter.

For adjacent pivots this gives rank-one testing and the canonical suffix-safe cut, assuming a polynomial-time terminal taboo test. For separated pivots in a safe graph, if all allowed starts have \(G\)-admissible suffix trajectories, a coherent cut sets a node to one exactly when its suffix is \(G\)-admissible and avoids taboo at its endpoint. The empty suffix is admissible. Admissibility passes to the successor and the suffix endpoint is unchanged along each edge.

## A compact trajectory through the guard's support

For any stateful derivative \(A_j\), the upper-prefix map through \(j-1\) is injective on the retaining raw prefixes. Indeed, at two retaining prefixes in one higher-output fibre, comparing the earlier prefix with own bit one to the later prefix with own bit zero would reverse their output order.

For every fixed clock and raw assignment through \(i-1\) outside \(x_a,x_b\), at least one pair value gives retention. The mixed coefficient is nonzero and does not depend on the fixing. A fibre of the output prefix through \(a-1\) with \(h\) raw preimages thus has at least \(h2^{i-a-2}\) retaining extensions through \(i-1\), all in the same output-prefix block of capacity \(2^{i-a}\). Consequently \(h\le4\). The [compact radix trajectory algorithm](compact-radix-trajectories.md) annotates this prefix with a polynomial-size grammar. Row \(a\) is a one-bit component and is annotated using its finite table.

The Boolean quadratic \(A_i\) is determined by constantly many affine observations. To compute \(G\), use the [constructive observation algorithm](odd-prime-ordered-word-products.md#a-constructive-observation-lemma) on the variables \(t,u\) while leaving the middle bits and \(x_b\) free. For each attainable observation value, recover a representative fixed \(t,u\) by a finite-offset dynamic program. The condition fails precisely when the squarefree polynomial
\[
(1-A_i|_{x_b=0})(1-A_i|_{x_b=1})
\]
is nonzero on the remaining middle cube. The result of this coefficient test is a fixed lookup of the observations, so \(G\) has a bounded-degree squarefree polynomial. For \(a=b-1\) the mixed coefficient ensures \(G=1\) directly. Include the time observations for \(G\) in the initial grammar and evaluate it at every reachable terminal after annotating the prefix through \(a\). Those terminals give all actual higher contexts on the interval, so this tests admissibility independently of the middle and tail.

At any admissible \((t,u)\), the middle map on rows \(a+1,\ldots,b-1\) has fibres of size at most two. Each raw middle word in a fibre has a retaining choice of \(x_b\), with \(2^{i-1-b}\) further free extensions through \(i-1\). Injection places them in the common output block of capacity \(2^{i-b}\). The conditioned band extraction below and the compact grammar algorithm annotate this middle block, then annotate bit \(b\) by its one-bit table. This gives the complete actual trajectory through raw row \(b\).

## Conditional extraction of arithmetic bands

Consider a contiguous triangular state block and a bounded-degree Boolean predicate \(Q\) of the clock and raw state above the block. Suppose every induced block map at a context with \(Q=1\) has fibres bounded by a fixed constant. The [balanced-window argument](odd-field-radix-bands.md#balanced-windows) applies on that domain. For each fixed admissible context, the total unequal-split potential over the block has the same constant upper bound as before. Taking the expectation over all contexts, charging zero on \(Q=0\), gives a constant bound on the sum of bad-window probabilities restricted to the domain.

In the coefficient tests for arithmetic band extraction, multiply each label, reconstruction, and recurrence diagnostic by \(Q\). A nonzero tested product has bounded degree and constant lower support density on the full joint binary cube. To see this, fix variables outside any maximal monomial, which keeps its nonzero coefficient. At least one assignment of the monomial's variables witnesses nonvanishing. Since a failed diagnostic implies a bad window on the domain, only constantly many rows are marked. The unmarked runs give exactly the original band formula
\[
X\longmapsto \left\lfloor (X+r2^w)/c\right\rfloor
\]
on \(Q=1\). Its divisor \(c\) is bounded, and the remainder \(r\) reads only the higher raw prefix and the clock. The required tests and extractions remain polynomial because all diagnostic degrees and local window widths are fixed.

Only constantly many prescribed decoder rows determine a conditional block on its domain. These are its band heads and its bounded-width exceptional rows, as in the unconditioned extraction. If a long arithmetic band is subdivided, its head determines the divisor and starting remainder of the original band; at a sub-band beginning after \(q\) of its raw bits, the remainder is \((2^q r+Y)\bmod c\), where \(Y\) is those \(q\) already known higher bits interpreted numerically. Thus refinements of the partitions do not require new schedule information from lower rows.

## The annihilator has dimension at most two

Let \(S=\{(t,x_{\le b}):A_i=1\}\) and let \(V\) be the vector space of affine forms \(L\) in those coordinates with \(A_iL=0\) identically on the binary cube. This is a polynomial-size linear system in the coefficients of \(L\). Write \(n=m+b\). Since \(A_i\) is a nonzero quadratic, \(S\) has at least \(2^{n-2}\) points. Since \(S\) is nonempty, a form in \(V\) is determined by its linear part, and if \(d=\dim V\) the common solution space of \(V\) meets the Boolean cube in at most \(2^{n-d}\) points. In fact after choosing \(d\) pivot variables, each assignment of the other Boolean variables extends to at most one solution. Hence \(d\le2\).

Fix a retained clock and upper raw prefix through \(b\). Every extension through \(i-1\) is retained. The image of this extended block under the upper map through \(i-1\) has a fixed higher prefix through \(b\). The retaining-prefix injection is therefore an increasing bijection on its possible output suffixes, and the suffix through \(i-1\) is copied bit by bit. It follows that every \(A_j\), \(b<j\le i\), is constantly one on lower raw bits at that retained upper context. Rows \(j>i\) have no state dependence by definition.

Thus \(A_j\) for \(j>b\) has no term quadratic in two lower raw bits. The coefficient of each lower raw bit is an affine form in \(t,x_{\le b}\) that vanishes on \(S\), and belongs to \(V\). Let \(L_1,\ldots,L_d\) be a computed basis. There are at most \(p^2\) profiles \(z=(L_1(t,x_{\le b}),\ldots,L_d(t,x_{\le b}))\). A profile indicator is the bounded-degree polynomial
\[
P_z=\prod_{\nu=1}^d\bigl(1-(L_\nu-z_\nu)^{p-1}\bigr).
\]
Unattained profiles have zero indicator by coefficient comparison and may be omitted.

On one profile all lower slopes of each derivative are fixed. An affine function of Boolean variables over an odd prime field that is Boolean is constant or a literal. For a nonzero slope its sign is forced by the value at zero, and two nonzero slopes would give the forbidden value two or minus one on their double unit vector. Accordingly, on this profile each \(A_j\) is either independent of lower raw state or a fixed literal of one lower bit.

## A common partition of the tail

On a profile with a literal row, let \(k\) be the last such row, and let \(x_\ell\) be its literal's bit. For a fixed clock and fixed prefix through \(b\) in this profile, the induced map on rows \(b+1,\ldots,\ell-1\) has fibres of size at most two. Each member of such a fibre extends to \(2^{k-1-\ell}\) retaining raw prefixes through \(k-1\), using the one retaining value of \(x_\ell\). Their images per member lie in the same output-prefix block with total capacity \(2^{k-\ell}\). Apply conditional band extraction on the domain \(P_z=1\). Row \(\ell\) is kept separately as a one-bit block.

For any fixed prefix through \(\ell\) with the retaining value of the literal, the injection argument gives an increasing bijection on the following bits through \(k-1\). Thus for \(\ell<j<k\) every \(A_j\) is identically one on this branch. Its lower-state part is affine, so no such row can depend on a lower state bit other than \(x_\ell\). Row \(k\) is the fixed literal and the later rows have no lower-state dependence. Consequently after \(\ell\) the own derivatives depend on the clock and raw prefix through \(b\), and possibly \(x_\ell\) only. On a profile with no literal row take \(\ell=b\) and omit the additional one-bit block.

With these higher bits fixed, the own derivatives in the remaining tail are nested. If a row retains everywhere on that tail, the higher tail prefix injects into a same-size range and is the identity by order. All earlier rows there therefore retain everywhere. Taking differences between consecutive derivatives, with a leading one and a trailing zero, gives indicators of possible first reset depths, including the identity mode. Multiply these differences by \(P_z\) and substitute zero for every unnecessary lower variable. They are disjoint Boolean polynomials of fixed degree on the clock, upper prefix and optional pivot bit. Every nonzero one has constant support density, so there are only constantly many possible first reset depths for the entire profile. They can be computed by coefficient tests.

Overlay the partitions for the constantly many profiles. This produces a common partition of the tail into constantly many one-bit special blocks and long bands. On each realized profile a long band is either arithmetic, identity, or strictly triangular. The last case is in the portion after \(\ell\), at or below the first reset depth. In that case **every row of every later component is strictly triangular at the same slot**, for the fixed higher context. This is the property needed for the endpoint algorithm. Changes of a strictly triangular band's write values within one profile are allowed, and the write polynomials need not be included in its grammar.

## Endpoint recursion using simultaneous suffix resets

Include the clock observations of the bounded set of special and arithmetic-head rows, the profile forms, and the reset tests in the original grammar. A reset test on a nested band needs only the head's own derivative with unused lower bits fixed. This is a Boolean quadratic, so bounded observation extraction applies. A band profile is determined by the true high trajectory already attached to the grammar. In a strictly triangular band mode the reset test also uses its profile's pivot bit, which is in an earlier component. This determines all relevant mode schedules while permitting the actual write values in the strict mode to vary separately.

Suppose a call is given a complete current state, an interval, and a grammar of the actual higher trajectory for the unprocessed suffix. For a one-bit special component, annotate it by its finite table and recurse once. Consider a long current band and mark explicitly in the grammar those slots where it uses the strictly triangular mode. The annotated higher prefix determines this predicate without reading that band. If the current suffix has \(w\) bits, locate the last at most \(w\) marked slots using capped counts and rank selection on the grammar. If at least \(w\) exist, discard the interval before the earliest selected slot and choose an arbitrary current suffix input there.

This restart is exact for the endpoint. Two runs with the same higher-prefix trajectory preserve their common suffix prefix across every triangular update. At each selected slot all currently unprocessed rows are strictly triangular, so agreement increases by at least one bit. After \(w\) such slots the runs agree completely. This statement allows intervening arbitrary triangular slots. [Lean prefix agreement and suffix forgetting](TriangularSuffixForgetting.lean)

Now split the remaining interval at the selected marked slots. On each intervening interval the current band uses only arithmetic or identity maps. Annotate by the compact radix algorithm and recurse on later components with the resulting grammar. At a marked single slot, apply the original full decoder directly to the current state using the actual numerical address, recovered from the grammar's ordered lengths. A representative clock at a grammar terminal need not give these writes. Pass the resulting complete state from each interval or single slot to the next. If there were fewer than \(w\) marked slots, keep the original current suffix. Every call produces at most \(w+1\) recursive subcalls, the component count is a constant, and each annotation and grammar restriction is polynomial. This proves the claimed uniform polynomial-time endpoint algorithm.

## A nonspanning rank-one family

Use two high bits \(x_1,x_2\) and an arbitrarily long tail \(y\). Let \(h\ge2\), leaving at least two tail positions after \(h\). Define a triangular tail map \(Q\) by
\[
Q_1=x_2,\qquad Q_j=y_{j-1}\ (2\le j\le h),\qquad
Q_{h+1}=y_hy_{h+1},\qquad Q_j=0\ (j>h+1).
\]
For either fixed high state it is ordered because the visible initial copy determines the raw tail prefix through \(h-1\), and the next product bit is nondecreasing on the resulting tie. Use \(Q\) on raw upper words \(00,01\), the constant all-ones tail on \(10\), and identity on \(11\). Each tail row is the joint cubic
\[
(1-x_1)Q_j+x_1(1-x_2)+x_1x_2y_j.
\]
The two upper output rows are \(\tau,x_1x_2\), where \(\tau\) is the least significant clock bit. The merged upper inputs are \(00,01,10\). Their tails begin with zero, begin with one, and are all ones, respectively. These sets are in the required order. The retaining input \(11\) has a larger upper output and no tie with those groups.

The last derivative is \(A_i=x_1x_2\), with an adjacent pivot and affine support codimension two. The earlier derivative at tail row \(h+1\) equals \((1-x_1)y_h+x_1x_2\), so it genuinely reads a lower raw bit. The first two slots send every upper state into \(10\). The third slot applies the all-ones tail reset, giving full product rank one. Thereafter the upper input alternates between \(00\) and \(10\), so some actual trajectories mix a long right shift with a strict reset of the full tail. Every individual letter is nonconstant, and some fibres are exponential in the tail length.

## A separated pivot at rank one over the ternary field

For an unbounded pivot gap choose \(a=1\) and any \(b>1\). Over \(\mathbb F_3\) use
\[
A=x_1+x_b+x_1x_b+t_0(1-x_1+x_b)
\]
with \(t_0\) the highest clock bit. At \(t_0=0\) this is the XOR of \(x_1,x_b\), and at \(t_0=1\) it equals \(1-x_b+x_1x_b\). Thus \(G=1\) for all clock and upper profiles. On the first \(b\) bits use a right shift at \(t_0=0\) and identity at \(t_0=1\). On each tail row use \(A y_j+(1-A)x_1\). These rows are triangular and joint cubic. In any merged pair of upper states at \(t_0=0\), if \(x_1=0\) the earlier raw state has constant-zero tail and the later one retains. If \(x_1=1\) the earlier retains and the later has constant-one tail. Hence the letter is ordered. After \(b\) initial shifts all upper states are zero, and one more such slot resets every tail to zero. This gives full rank one if the initial clock half is long enough, without any constant letter when \(b\ge2\).

## A menu of pivots bypasses some failures of admissibility

Choose \(a\) to be the deepest partner of \(b\) with a nonzero coefficient on \(x_ax_b\). Write \(A_i=a_0+\Delta x_b\). Here \(\Delta\) is affine and depends only on the clock and raw bits through \(a\). Each fixed clock and raw prefix through \(a-1\) has at least one choice of \(x_a\) with \(\Delta\ne0\). At such a high context \(A_i\) is a literal of \(x_b\), whose sign is determined by \(\Delta\). Hence \(a_0\) at this context is constant on the middle bits. Their pure quadratic coefficients in \(a_0\) are independent of the high context, so they vanish.

Every remaining middle slope in \(a_0\) is affine in the clock and raw prefix through \(a\), and its support is contained in \(\Delta=0\). This zero set has density at most one half because the slope on \(x_a\) in \(\Delta\) is nonzero. A nonzero affine slope has support density at least one half, so every nonzero middle slope is active everywhere on \(\Delta=0\). At each fixed high context the remaining function is affine Boolean and has at most one active slope. Consequently at most one middle bit \(x_c\) has a slope that is not identically zero. If it exists, on every context with \(\Delta=0\) the guard is a literal of \(x_c\). Its sign can depend on the high context. If no such slope exists, the guard is constant on the remaining state cube for every context with \(\Delta=0\).

In the literal case the endpoint result holds for all trajectories, including those where \(G\) fails. Start with the compact grammar through \(a\), using the mixed coefficient as before. Use the two bounded-degree domains \(Q=1\) given by \(\Delta\ne0\) and \(\Delta=0\), with guaranteed pivot \(x_\ell=x_b\) and \(x_\ell=x_c\), respectively. On each domain, a retaining choice of the guaranteed pivot works independently of all other remaining bits. Thus the prefix from \(a+1\) through \(\ell-1\) has cap two on that domain. Apply conditional band extraction to it. Keep the guaranteed pivot as a one-bit block.

For the suffix after \(\ell\), work with the set of retained points in the clock and prefix through \(\ell\) on that domain. Its indicator is \(QA_i\) with unused lower bits set to zero, which is a nonzero polynomial of bounded degree. Thus its affine annihilator has bounded dimension by the same pivot-coordinate count. At each retained point, the increasing bijection argument eliminates all products of two bits below \(\ell\) in the derivatives of later rows and places their lower slopes in this annihilator. Split into its constantly many value profiles, keeping \(Q=1\) as part of each domain condition. The tail classification and nested-mode extraction apply there without change.

Overlay the bounded number of partitions for both choices of \(\ell\) and their annihilator profiles. For every component before the currently selected \(\ell\), the profile needed to choose its arithmetic map is just \(Q\), known from the trajectory through \(a\). For every component after that pivot, the necessary annihilator observations use only previously processed bits through \(\ell\). The simultaneous-reset recursion is therefore applicable to this overlay. The same argument permits a domain on which \(A_i=1\) identically on the lower cube, treating the prefix through \(a\) as the pivot boundary. For the deepest choice of \(a\), this reduces the remaining guard hypothesis precisely to avoiding high contexts on which \(A_i\) vanishes on the entire lower cube.

## Joint quadratic specialization and scope

Every ordered triangular word of joint degree at most two over a fixed odd field has polynomial-time endpoints, rank-one testing and canonical suffix cuts without any retention-guard hypothesis. Here all derivatives are affine Boolean functions on the entire clock and state cube, hence constants or single literals. If there is a last stateful derivative reading \(x_b\), its retaining half supplies a two-fibre prefix through \(b-1\). Annotate it and bit \(b\) as above. Beyond \(b\), all lower slopes are constant and vanish on the retaining half, so they vanish everywhere. The remaining own derivatives are nested and give a constant number of strict-reset or identity bands. If there is no stateful derivative, this nested classification starts at the first row. The same endpoint recursion applies.

The finite suffix-forgetting theorem is checked in Lean. The codimension bound, conditional structural extraction, family and endpoint recursion are written proofs. The affine observation theorem for Boolean cubics and the compressed arithmetic annotations are the cited inputs. The new step is to use the low-dimensional annihilator profiles to locate simultaneous suffix resets and to isolate their actual writes, even when their full state trajectories have no bounded-observation grammar.
