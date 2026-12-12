# Removing the clock from the maximal-rank test

Fix a degree bound \(d\ge1\). An input word has \(w\ge d\) state bits, \(q\) address bits and a legal binary interval of addresses. Its decoder is specified by multilinear polynomials over \(\mathbb F_2\) of joint degree at most \(d\). Every legal letter is promised to be nondecreasing in numerical order on the full \(N=2^w\) state chain. Let \(R=N-2^{w-d}\), the [maximum rank of a nonidentity letter](maximal-ordered-rank.md).

**Rank test.** Testing whether the full product has rank at least \(R\) reduces in deterministic polynomial time to the same test for one address-free letter. Consequently the word test is polynomial time at polynomial physical width, even when the time interval is exponential and there is no individual-rank promise. At general width, the single-letter and word tests are polynomial-time equivalent.

**Suffix test.** There are polynomially checkable shape conditions and local laws on consecutive addresses. For any word satisfying the shape conditions, let \(B\) count the consecutive pairs violating the laws. Exact point evaluation of an arbitrary suffix takes \((B+1)\) times a polynomial in the decoder and address lengths. If a polynomial upper bound on \(B\) is given, membership in this class is polynomial-time decidable. A safe graph in the class has uniformly polynomial-time canonical cut queries when its forbidden-terminal test is polynomial time. This conclusion allows arbitrary sparse-side collisions at the last letter of each passing run and has no bound on the rank lost on a bad pair.

## Shape conditions

The all-identity word and the empty word are handled directly. Otherwise let \(j\) be the highest raw output coordinate that differs from its identity bit anywhere on the legal state-address domain. Higher coordinates are invariant. Put \(H=2^j\) and partition states by their unchanged high prefix into panels of size \(2H\). At an address \(t\), the top local decoder row is an ordered bit threshold. Its disagreement with the identity bit has size \(|T-H|\) in a panel, where \(T\) is the length of the input segment whose outputs lie below \(H\). The defect in this panel is at least \(|T-H|\). The two sides of the split can contribute at most \(\min(T,H)\) and \(\min(2H-T,H)\) distinct outputs.

If the product rank is at least \(R\), every letter has rank at least \(R\). At an address where the leading disagreement is nonzero its state degree is exactly \(d\) and its support has minimum weight \(2^{w-d}\). A degree-\(d\) state monomial cannot have a clock-dependent coefficient, so a single shared degree-\(d\) pivot monomial certifies that this leading row is active at every address. The same weight conclusion then holds at every address. To test this, take such a pivot on variables \(u_1,\ldots,u_d\) if one exists and write \(z\) for the other state bits. Each restriction with fixed \((t,z)\) has odd support parity in \(u\). It has exactly one support point iff the leading disagreement has weight \(2^{w-d}\) at that address. At minimum weight this point has coordinates given by one plus the coefficients of the products of all pivot variables except \(u_i\). The coordinates are affine in \((t,z)\) by the joint degree bound. Compare the given row with the product of the \(d\) indicators of these coordinates. This is a polynomial identity on each aligned clock cube, testable in polynomial time at fixed degree. A missing pivot or a failed identity precludes rank at least \(R\).

On passing, the support in raw state is a parallel affine flat at each valid address. Its projection on the high-prefix bits is the active panel set \(P_t\). There is a fixed power of two \(s\), with \(1\le s\le H\), giving the support size in every active panel. The projected equations have fixed left sides and clock-affine right sides. The leading raw bit is constant on each active fibre, hence the sign is affine on the active panel-address domain. An upward panel has \(T=H-s\) and a downward panel has \(T=H+s\). Require also that every inactive panel be identity, which is necessary for the rank threshold. This condition can be tested on affine pieces outside \(P_t\), split by the first unsatisfied projected equation. These tests are the shape conditions. They allow arbitrary sparse-side collisions and holes on the dense output side of active panels.

## Completed images and consecutive laws

For a letter \(f\), define \(I(f)\) panel by panel. In an inactive panel use the full panel. In an upward panel use the union of \(f([0,H-s))\) and \([H,2H)\). In a downward panel use the reflected definition. The actual image is contained in \(I(f)\). The completion has size \(R\) if each sparse side is injective.

Call a consecutive pair \(f,g\) good when the active panel sets agree and the following local identities hold in every common active panel. Inputs in the table are local values.

| Crossings in \(f,g\) | Local laws |
|---|---|
| Upward, upward | \(f(x)=x\) for \(x<H-s\), and \(g(y)=y\) for \(H\le y<2H\). |
| Downward, downward | \(f(x)=x\) for \(H+s\le x<2H\), and \(g(y)=y\) for \(y<H\). |
| Upward, downward | \(g(f(x))=x\) for \(x<H-s\), and \(g(y)=y-s\) for \(H\le y<H+s\). |
| Downward, upward | \(g(f(x))=x\) for \(H+s\le x<2H\), and \(g(y)=y+s\) for \(H-s\le y<H\). |

Each good pair gives sparse injectivity of \(f\), dense-side surjectivity of \(g\) and

\[
g(I(f))=\operatorname{im}(g)=I(g).
\]

For same-sign upward crossings, \(I(f)\) contains the whole sparse input segment of \(g\) and the upper half that \(g\) fixes. All outputs of its dense input side lie in that upper half. For an upward to downward crossing, the subset \(f([0,H-s))\) supplies the first \(H-s\) lower outputs of \(g\) by the composition law. The first \(s\) upper inputs of \(I(f)\) supply the remaining \(s\) lower outputs. The rest of the upper half of \(I(f)\) contains the whole sparse input side of \(g\). Reflection proves the other directions. Neither argument needs \(g\)'s sparse side to be injective. [Lean image equalities](ExtremalRankTerminal.lean)

The existence of a bad pair whose first address belongs to any given range is polynomial-time decidable. Split that range into binary cubes, then by the first address's least significant zero bit, so forming its successor is affine on each piece. Compare the projected equations, then restrict to the appropriate affine panel and sign equations. Break the local input intervals into aligned binary cubes. The crossing translations are affine on their ranges because the translation size \(s\) is a power of two dividing \(H\). Composition of two rows of degree at most \(d\) has degree at most \(d^2\). Thus each proposed failure is a nonzero bounded-degree polynomial on an affine space. After affine elimination, evaluation on points of weight at most the degree suffices to decide nonzeroness. This test and binary search find the first bad pair in a queried range.

## Evaluating a passing run

In a run with no bad pairs, every letter except the final one is injective on its sparse side by its outgoing pair law. Thus its completion has exactly \(R\) points. For every pair not leading to the final letter, the next map sends the preceding completion onto a completion of the same size. Since it is nondecreasing, it preserves the ordinal in this ordered set. The first letter's actual image can be a proper subset of its completion. The actual trajectory still lies in the completion, and the ordinal argument starts at the result of the first point evaluation.

To evaluate from an arbitrary input, evaluate the first letter, obtain that result's ordinal in the first completion, and select the same ordinal in the penultimate completion. Then evaluate the final letter once. A single-letter run is evaluated directly. The rank and select operations on the completions are exactly the [panel count and sparse binary search](maximal-ordered-rank.md#image-rank-and-select). They use only sparse-side injectivity, the given affine panel set and the dense half explicitly added to the completion. In particular no assumption about the product rank enters this endpoint computation.

Locate each bad pair in the requested suffix by interval searches. The bad edges split the requested word into at most \(B+1\) passing runs. Evaluate these runs in order, supplying the current state at each boundary. This proves the claimed time bound, and searching for \(B+1\) violations tests any specified bound \(B\). It gives the canonical cut by evaluating the suffix endpoint at a supplied layer and state and applying the terminal predicate. No table of cut labels is part of the input.

## Exact rank and a strict example

If rank is at least \(R\), each adjacent pair must also have rank at least \(R\) and all letters attain the extremal rank. The [extremal pair characterization](maximal-ordered-rank.md#shared-clock-structure-and-a-polynomial-pair-test) forces every pair to be good. The first letter must fill its dense output side in every active panel. This last property is polynomial-time testable directly on the first address. Check both endpoint values and absence of a jump over an output on the dense input interval. On adjacent inputs let \(a,b\) be the respective outputs and \(z_i=a_i+b_i\) their bit differences. Given \(a\le b\), a jump larger than one occurs exactly if some \(i<j\) has \(z_j=1\) and either \(z_i=0\) or \(a_i=0\). This gives a disjunction of polynomial nonzeroness tests of degree at most \(2d\) after restricting by the adjacent input's least significant zero bit.

Conversely, suppose the shape test, every pair test and the first dense-side test pass. With at least two letters the first letter has sparse injectivity, so its full image is its completion. The pair image equalities imply inductively that the entire word has **exactly the full image of its last letter**, even if that image has fewer than \(R\) points. For a single letter this equality is immediate. Thus one only has to check the last letter after these deterministic preliminary tests. At polynomial physical width use direct enumeration at that one address. For general width the reduction outputs the static last letter in the passing case and a fixed negative instance if any necessary test fails. Identity and empty words give a fixed positive instance. The reverse reduction uses a one-letter interval.

For a strict example, on a three-bit local chain take

\[
F=(0,1,2,4,4,5,6,7),\qquad
G=(1,1,3,4,4,5,6,7).
\]

Both have the same upward cutoff. The difference is in the low output row and equals \((1+x_2)(1+x_0)\). Hence a single highest clock bit can switch from \(F\) to \(G\) in joint degree three. Use the legal range containing \(2^q\) copies of \(F\) and one final \(G\). Add any number \(a\) of unchanged high state bits. All pair tests pass and point queries are polynomial, but the product rank is \(6\cdot 2^a\), below the extremal \(7\cdot 2^a\) threshold.

## The shape persists through the first weight gap

Put \(\delta=2^{w-d}\). The same shape conditions are necessary whenever the product defect is strictly less than \(3\delta/2\). The [binary Reed–Muller weight gap](https://www.aimspress.com/aimspress-data/math/2024/5/PDF/math-09-05-518.pdf#page=5) implies that a nonzero leading disagreement below this bound already has minimum weight \(\delta\). In degree one the statement follows from the weights of affine functions. The degree-\(d\) pivot remains shared over the clock, so the active panel description is unchanged.

Fix an address. If an inactive panel were nonidentity, choose a projected active-set equation violated there. Its opposite hyperplane in the preserved high prefix lies entirely in inactive panels and contains that nonidentity point. Restricting to this hyperplane resolves one state bit affinely and leaves \(w-1\) free bits. Use the highest changed row on the restriction. Every prefix above that row stays invariant there. Its nonzero disagreement has weight at least \(2^{w-1-d}=\delta/2\), and the local threshold bound charges at least this much rank loss on the inactive panels. This is disjoint from the loss \(\delta\) on the active panels. It contradicts the strict defect bound.

This corollary supplies the shape for the suffix algorithm on such inputs. Its running time still depends on the number of bad pairs.

Lean verifies the two local image equalities and the rule that successive full-image equalities give the full image of the final letter. The Boolean-algebra tests, the reflected cases, and the complexity and cut consequences are written proofs. [Lean](ExtremalRankTerminal.lean) · [Axiom audit](extremal-rank-terminal-audit.log)
