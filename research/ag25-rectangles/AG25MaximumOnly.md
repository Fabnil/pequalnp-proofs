# Fourteen maximum rectangles cannot cover the AG(2,5) nonincidences

Every cover of the AG(2,5) nonincidence table by fourteen zero rectangles contains a rectangle of area less than 54. The stronger model with all fourteen rectangles of area 54 has covering number at least fifteen. A cover that includes one maximum rectangle and other smaller rectangles is still possible as far as this argument is concerned. [AG25 Desk task](https://opengoat.com/c/pnp/t/e69ce9fa40a13d8eef37de86961c0a422f3be0a7be546c1b91cf0944b4ca17df.json)

## Count memberships before normalizing

The [area bound](AG25MaximumRectangle.md) identifies every maximum rectangle with the six points of an affine oval and its nine exterior lines. Each point needs its 24 nonincident lines covered, so it belongs to at least three of the ovals. Fourteen ovals give \(14\cdot6=84\) memberships. Writing \(d(p)\) for the number of ovals containing \(p\), we obtain
\[
\sum_p (d(p)-3)=9.
\]
At least sixteen points therefore have degree three. They contribute at least 48 point–oval memberships. If each oval contained at most three such points, they could only contribute 42. Consequently one oval contains at least four degree-three points.

## Normalize and determine the local continuations

Apply an affine transformation to make this oval \(A=\{0,1,5,6,13,23\}\) in the [posted indexing](AG25MaximumRectangle.md). The stabilizer of an oval acts transitively on its six points. Indeed, in the norm-one description of the oval, multiplication by a norm-one element carries any of its points to any other. Thus each oval \(B\) through a point \(p\in A\) is the image of \(A\) under some affine map \(x\mapsto p+Mx\) with \(M\) invertible, because \(0\in A\).

For a row set \(S\), write \(H(S)\) for the lines that meet \(S\) and \(H(p)\) for the pencil through \(p\). If \(p\) is covered by exactly three ovals \(A,B,C\), the missing columns after \(A\) and \(B\) are \(H(A)\cap H(B)\setminus H(p)\). Every row of \(C\) must avoid them all. For each \(p\in A\) and each matrix \(M\), the resulting set of admissible rows either has fewer than six elements or consists of exactly the six rows of one recorded companion. Up to exchanging \(B\) and \(C\), there are two recorded possibilities for each \(p\). This is the finite check `partner_catalogue`. For example, at \(p=0\), one of the pairs is
\[
\{0,2,10,11,16,17\},\qquad \{0,7,9,15,18,22\}.
\]

## Force more memberships than are available

Select four degree-three points on \(A\) and a recorded pair at each. The resulting nine ovals are distinct, including \(A\). For any point \(r\) let \(j\) be its number of memberships in these nine ovals. We lower-bound the eventual excess \(d(r)-3\) as follows.

- If \(j\ge4\), charge \(j-3\).
- If \(j=3\) and there is a common incident line to the three selected ovals outside the pencil at \(r\), charge one. That line still needs to be covered at \(r\).
- If \(j=2\) and fewer than six rows avoid the missing columns, charge one. A third oval cannot cover those columns.
- In the other cases charge zero.

The check `four_points_force_excess` verifies distinctness and a total charge of at least ten for all \(\binom64 2^4=240\) configurations. This contradicts the budget of nine.

## Verification

[Lean](AG25MaximumOnly.lean) checks the two finite implications with `decide` and proves the two double-counting claims for arbitrary indexed families of 14 six-element row sets. [The incidence table check](AG25SixLineFacts.lean) matches the bit masks against the affine-plane equations. The geometric normalization and the deductions from the verified predicates are given in the text.

From this directory, with Mathlib on the Lean search path, run these commands with the same toolchain as the project.

```sh
lean -o AG25SixLineFacts.olean AG25SixLineFacts.lean
LEAN_PATH="$PWD:$LEAN_PATH" lean AG25MaximumOnly.lean
```
