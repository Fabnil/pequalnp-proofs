# Constant-size lists can have quadratic-size cells

For each \(t\ge 2\) there is a full-image paired-XOR 2-CNF with \(R=3t\) retained free trees whose orientation lists all have cardinality \(2^t+t\). The list determines \(t^2\) independent reference bits. Thus exact model-list identification takes at least \(t^2\) binary queries on some input, even if queries are unrestricted functions of the phase. Each list indicator has algebraic degree at least \(t^2\). Nevertheless the minimum degree of a simultaneous selector is exactly two.

This is an obstruction to extending the exact model-list-cell argument of [ConstantAffineSelectors.md](ConstantAffineSelectors.md) using constant cardinality alone. A selector need not identify the list.

## Formula and quotient

Use rows \(a_1,\ldots,a_t\), each paired with a separate raw mate \(a'_i\), and a private pair \(h_i,k_i\) for each row. For each column \(j\), take \(t\) raw copies of a root \(b_j\), equate the copies, and pair copy \(i\) with a leaf \(B_{ij}\). These are all disjoint physical pairs. In addition to the copy equalities, use

\[
\begin{aligned}
a_i\lor a_{i'} &\qquad (i<i'),\\
a_i\lor B_{ij} &\qquad (1\le i,j\le t),\\
(a'_i\lor\neg h_i)\land(\neg a'_i\lor\neg k_i)
  &\qquad (1\le i\le t).
\end{aligned}
\]

Before imposing any phases, the private three-variable factors on \(a'_i,h_i,k_i\) are independent of one another and of the clauses on \(a_i,B_{ij}\). Every variable in these factors takes both values. Within a factor each binary projection has three points, so it has no signed equality. The formula on \(a_i,B_{ij}\) is positive and has only binary clauses on distinct variables. Setting all its variables to one, or setting just one of them to zero, satisfies it. Hence it contains no fixed variables or signed equalities. The column roots are independent before the phase equations and their copy equalities are the only identifications. Thus the signed quotient has exactly the row, private, and column trees described above. Each row and private tree has two used ports. Each column tree has \(t\ge2\) used leaves, so none is erased. There is no anchor and \(R=3t\), or \(3t+1\) if a dummy anchor is counted.

## Constant cardinality

Write \(u_i=a_i\oplus a'_i\), \(v_i=h_i\oplus k_i\), and \(x_{ij}=b_j\oplus B_{ij}\) for the independent phases. Use \(a_i,b_j,h_i\) as orientation coordinates. At fixed phase and row assignment, the private clauses extend uniquely with

\[
h_i=(a_i\oplus u_i)\,v_i,\qquad k_i=h_i\oplus v_i.
\]

If \(a'_i=0\) then \(h_i=0\) is forced. If \(a'_i=1\) then \(k_i=0\) is forced. Thus no additional condition is imposed on the row and column orientations.

There is at most one row with \(a_i=0\). When no row is zero, the column word is arbitrary, giving \(2^t\) orientations. When row \(i\) is the sole zero, the column word is forced exactly to \(b_j=\neg x_{ij}\) for every \(j\), giving one orientation for that row. The total is \(2^t+t\) at every phase. In particular the image is full. This number lies strictly between \(2^t\) and \(2^{t+1}\), so no list is affine.

## Quadratic information cost for the list

The list recovers every row \((x_{ij})_j\) by inspecting the column word of its unique orientation with row \(i\) the sole zero. Therefore, even with \(u,v\) fixed, the \(2^{t^2}\) cross-phase matrices give different lists. A deterministic adaptive binary-query tree identifying the list must have at least \(2^{t^2}\) leaves on these inputs. The argument also applies to arbitrary parity queries or other Boolean queries.

For any phase \((x,u,v)\), the list indicator on the slice where \(u,v\) take these same values is the indicator of the single matrix \(x\). Its multilinear polynomial is
\[
\prod_{i,j}\bigl(1+X_{ij}+x_{ij}\bigr)
\]
over \(\mathbb F_2\), with nonzero coefficient on the complete product of the \(t^2\) variables. Restricting variables to constants cannot increase degree. This also implies that a coordinate subcube containing a phase and preserving the full list must fix every cross phase. Fixing \(O(R)\) initial cover offsets still leaves the need to fix at least \(t^2-O(R)\) further cross phases. Here the explicit raw vertex cover \(\{a_i,a'_i:1\le i\le t\}\) reads no cross offset at all.

## Simultaneous selection has optimum degree two

Take every \(a_i=1\) and every \(b_j=1\). Then set \(a'_i=a_i\oplus u_i\), \(B_{ij}=b_j\oplus x_{ij}\), \(h_i=(1+u_i)v_i\), and \(k_i=h_i\oplus v_i\). The resulting raw assignment always satisfies the formula and realizes the phase. Every coordinate has degree at most two.

For the lower bound it suffices to assume the private root outputs \(h_i\) are affine. Fix the cross phases \(x\). For \(v=0^t\) the private equations give \(h_i(u,0^t)=0\) for all \(u\). Affinity implies the rectangle identity
\[
h_i(u,v)+h_i(u,0^t)=h_i(u',v)+h_i(u',0^t).
\]
Thus at \(v=1^t\) each \(h_i\) takes a constant value \(c_i\) as \(u\) varies. Take \(u_i=c_i\) for every \(i\). The private equations then force every \(a_i=0\), which violates a row clause since \(t\ge2\). An affine selector cannot exist.

[QuadraticModelCells.lean](QuadraticModelCells.lean) checks the private-pair normalization, a bijection counting the lists, recovery of the cross matrix from the list, the quadratic assignment's validity, and the rectangular contradiction for affine private outputs. The raw quotient, decision-tree and algebraic degree deductions are proved above.
