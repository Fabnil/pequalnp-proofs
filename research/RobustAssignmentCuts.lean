import RobustAssignmentPolicies

/-!
# Exchanging affine terms in approximate binary assignment circuits

The checked lemmas concern a circuit with nonnegative affine weights, real
biases and binary maxima. A fixed choice of maximum branches gives an affine
form. Cutting at a gate h separates this form into a context and a local term
multiplied by a nonnegative scale. The context accepts another choice of
branches below h and the resulting form stays below the circuit.

Let P and Q be permutations and select branches that attain the circuit at
their binary masks. Suppose the context scale at h for P is at most the one
for Q. Keep the edges of P with context coefficient at least theta, and the
edges of Q with scaled local coefficient at least theta. The union has a
matching of size at least n - 4 epsilon - 2 theta n. To see this, insert the
local form for P into the context for Q, and evaluate at the all-one matrix.
The value is at most n + epsilon. The context for Q and the local form for P
are monotone, so on their respective permutation masks this bounds their
combined value by n + epsilon as well. Since Q attains at least n - epsilon,
replacing the local form for P by that for Q at the smaller scale costs at
most 2 epsilon. Trimming the two support sets costs at most 2 theta n. The
upper approximation inequality on the union adds the last epsilon.

## Application to circuits with disjoint variable sets at affine sums

The following counting argument is analytical. For n >= 4, let the allowed
error be at most n/4096. At each affine gate require the predecessor circuits
with positive coefficients to have pairwise disjoint sets of input
variables. A predecessor's variable set counts both sides of a maximum and
only positive-coefficient inputs at affine gates. First assume that every
affine gate has at most two positive coefficients.

For each permutation P, fix an attaining policy and expand its computation
as a tree of the chosen maximum branches and the positive affine summands.
Each variable occurs at most once in this tree. Indeed, a divergence into
two occurrences of the same variable must happen at an affine gate, where
the two predecessor variable sets are disjoint. Mark an edge of P when its
coefficient at the output is at least theta = 1/4096. The row deficit lemma
bounds the number of unmarked rows by 2 epsilon / (1 - theta), so there are
more than n/3 marked edges. Descend to a subtree with more than n/3 marked
edges until neither child has that many. The stopping subtree has between
n/3 and 2n/3 marked edges, with a strict lower inequality. Its root h occurs
once in the tree, since it contains a marked variable. The context scale is
the product on its output path. The scaled local form has precisely those
marked edges of P in the subtree, and the context omits all of them.

Group the permutations by their selected gate h. In a nonempty group
choose P of smallest context scale. Let W be the rows omitted by the
thresholded context for P, so |W| > n/3. For any Q in the group, use the
exchange theorem. The theorem common_cut_boundary supplies a set J of rows
where the matching uses Q-edges. It satisfies |J| <= 2n/3, |W \ J| <= t and
|sigma(J) \ J| <= t, where sigma = P^{-1}Q and
t = floor(4 epsilon + 2 theta n) <= n/512.

Write B = sum_{i=0}^t binom(n,i). Among uniform k-subsets J, the fraction
with |W \ J| <= t is at most B (2/3)^{|W|-t}. Choose up to t exceptions in W
and require the remaining specified rows to lie in J. A uniform k-subset
contains any fixed u-set with probability at most (k/n)^u. For a fixed J
with size k and a uniform permutation Q, sigma(J) is a uniform k-subset.
At most sum_{i=0}^t binom(k,i) binom(n-k,i) <= B^2 of those k-subsets have at
most t exits from J. Summing over J cancels the denominator binom(n,k).
Summing over k shows the group occupies at most
(n+1) B^3 (2/3)^{|W|-t} of all n! permutations.

The binomial theorem at x = 1/128 gives B <= (1+x)^n x^{-t} <= 2^{n/64+7t}.
The last inequality follows from (1+1/128)^64 <= sum_{j>=0} (1/2)^j = 2.
Since 2/3 <= 2^{-1/2}, the group fraction is at most
(n+1) 2^{3n/64+(43/2)t-n/6} <= (n+1) 2^{-n/16}. Thus at least
2^{n/16}/(n+1) gates are needed.

For general affine fan-in, flatten affine regions at the two inputs of
each maximum and at the output. The leaves of such a region are raw
coordinates or earlier maximum outputs. Two distinct nonconstant leaves
have disjoint variable sets by separating them at their first affine
divergence. Constant leaves contribute to the real bias. Replace each
flattened sum by a binary tree of weighted sums to preserve disjointness.
With a maxima there are at most 2a+1 sums of at most n^2+a leaves, so the
binary circuit has at most n^2+a+(2a+1)(n^2+a+1) gates. It follows that
a = 2^{Omega(n)} is required. The result applies to the usual subset
dynamic program for assignment, whose sums combine one row with a
subproblem on preceding rows, and to other circuits satisfying the same
disjointness condition.

Hertrich and Stargalla obtain an exact real-input lower bound for scalar
tropical circuits by decomposing the Birkhoff polytope into rectangles.
Here the cut exchange and its error bound use only binary matrices and
allow signed biases. The paper is at https://arxiv.org/abs/2607.11540.
-/

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly child child_lt eval eval_max_of_gate)

variable {V : Type} {s : ℕ}

/-- A real affine function with nonnegative variable coefficients. -/
structure AffinePiece (V : Type) where
  bias : ℝ
  weight : V → ℝ
  nonneg : ∀ v, 0 ≤ weight v

noncomputable def AffinePiece.eval [Fintype V] (L : AffinePiece V) (w : V → ℝ) : ℝ :=
  L.bias + ∑ v, L.weight v * w v

theorem AffinePiece.eval_mono [Fintype V] (L : AffinePiece V) : Monotone L.eval := by
  intro x y le
  unfold AffinePiece.eval
  exact add_le_add le_rfl (Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (le v) (L.nonneg v))

private noncomputable def AffinePiece.coordinate (v : V) : AffinePiece V := by
  classical
  exact ⟨0, fun u => if u = v then 1 else 0, fun u => by split <;> norm_num⟩

private theorem AffinePiece.eval_coordinate [Fintype V] (v : V) (w : V → ℝ) :
    (AffinePiece.coordinate v).eval w = w v := by
  classical
  unfold AffinePiece.eval
  rw [Finset.sum_eq_single v]
  · simp [AffinePiece.coordinate]
  · intro u _ different
    simp [AffinePiece.coordinate, different]
  · simp

private noncomputable def AffinePiece.combine {I : Type} [Fintype I]
    (bias : ℝ) (a : I → ℝ) (nonnegative : ∀ i, 0 ≤ a i) (L : I → AffinePiece V) : AffinePiece V where
  bias := bias + ∑ i, a i * (L i).bias
  weight v := ∑ i, a i * (L i).weight v
  nonneg v := Finset.sum_nonneg fun i _ => mul_nonneg (nonnegative i) ((L i).nonneg v)

private theorem AffinePiece.eval_combine {I : Type} [Fintype I] [Fintype V]
    (bias : ℝ) (a : I → ℝ) (nonnegative : ∀ i, 0 ≤ a i) (L : I → AffinePiece V)
    (w : V → ℝ) : (AffinePiece.combine bias a nonnegative L).eval w =
    bias + ∑ i, a i * (L i).eval w := by
  simp only [AffinePiece.eval, AffinePiece.combine, mul_add, Finset.sum_add_distrib,
    Finset.sum_mul, Finset.mul_sum, mul_assoc, add_assoc]
  rw [Finset.sum_comm (s := (Finset.univ : Finset V))]

private def AffinePiece.forget (L : AffinePiece (Option V)) : AffinePiece V where
  bias := L.bias
  weight v := L.weight (some v)
  nonneg v := L.nonneg (some v)

private theorem AffinePiece.eval_fill [Fintype V] (L : AffinePiece (Option V))
    (w : V → ℝ) (z : ℝ) : L.eval (fun v => v.elim z w) = L.forget.eval w + L.weight none * z := by
  simp only [AffinePiece.eval, AffinePiece.forget, Fintype.sum_option, Option.elim]
  ring

private def policyPick (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) : Bool :=
  if member : g ∈ C.nonlinearGates then p ⟨g, member⟩ else false

/-- The extra coordinate `none` represents the value supplied at the cut. -/
private noncomputable def expandedPiece (C : Circuit V s) (p : MaxPolicy C)
    (stop : Option (Fin s)) (g : Fin s) : AffinePiece (Option V) :=
  if stop = some g then AffinePiece.coordinate none else
    match C.gates g with
    | .input i => AffinePiece.coordinate (some i)
    | .affine bias a nonnegative =>
      AffinePiece.combine bias a nonnegative (fun i => expandedPiece C p stop (child g i))
    | .nonlinear _ _ l r => expandedPiece C p stop (child g (if policyPick C p g then l else r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem expanded_eval_eq [Fintype V] (C : Circuit V s) (p : MaxPolicy C)
    (stop : Option (Fin s)) (w : V → ℝ) (z : ℝ)
    (fill : ∀ j, stop = some j → z = policyEval C p w j) (g : Fin s) :
    (expandedPiece C p stop g).eval (fun v => v.elim z w) = policyEval C p w g := by
  rw [expandedPiece]
  split
  · rename_i stopped
    rw [AffinePiece.eval_coordinate]
    exact fill g stopped
  · rw [policyEval]
    cases C.gates g with
    | input i => exact AffinePiece.eval_coordinate _ _
    | affine bias a nonnegative =>
      rw [AffinePiece.eval_combine]
      apply congrArg (fun x : ℝ => bias + x)
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [expanded_eval_eq C p stop w z fill (child g i)]
    | nonlinear _ _ l r =>
      exact expanded_eval_eq C p stop w z fill (child g (if policyPick C p g then l else r))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

private theorem expanded_eval_le [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (p : MaxPolicy C) (stop : Option (Fin s)) (w : V → ℝ) (z : ℝ)
    (fill : ∀ j, stop = some j → z ≤ eval C w j) (g : Fin s) :
    (expandedPiece C p stop g).eval (fun v => v.elim z w) ≤ eval C w g := by
  rw [expandedPiece]
  split
  · rename_i stopped
    rw [AffinePiece.eval_coordinate]
    exact fill g stopped
  · cases gate : C.gates g with
    | input i =>
      rw [AffinePiece.eval_coordinate, eval, gate]
      exact le_rfl
    | affine bias a nonnegative =>
      rw [AffinePiece.eval_combine, eval, gate]
      exact add_le_add le_rfl (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (expanded_eval_le C maxOnly p stop w z fill (child g i)) (nonnegative i))
    | nonlinear f mono l r =>
      rw [eval_max_of_gate C maxOnly w g gate]
      cases choose : policyPick C p g with
      | false =>
        simpa [choose] using (expanded_eval_le C maxOnly p stop w z fill (child g r)).trans
          (le_max_right (eval C w (child g l)) _)
      | true =>
        simpa [choose] using (expanded_eval_le C maxOnly p stop w z fill (child g l)).trans
          (le_max_left _ (eval C w (child g r)))
termination_by g.val
decreasing_by all_goals exact child_lt _ _

/-- The affine form selected by a fixed policy at a gate. -/
noncomputable def policyPiece (C : Circuit V s) (p : MaxPolicy C) (g : Fin s) : AffinePiece V :=
  (expandedPiece C p none g).forget

/-- The policy context cut at `h`, with zero supplied in place of that gate. -/
noncomputable def contextPiece (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) : AffinePiece V :=
  (expandedPiece C p (some h) g).forget

noncomputable def contextScale (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) : ℝ :=
  (expandedPiece C p (some h) g).weight none

theorem contextScale_nonneg (C : Circuit V s) (p : MaxPolicy C) (h g : Fin s) :
    0 ≤ contextScale C p h g := (expandedPiece C p (some h) g).nonneg none

theorem policyPiece_eval [Fintype V] (C : Circuit V s) (p : MaxPolicy C) (w : V → ℝ) (g : Fin s) :
    (policyPiece C p g).eval w = policyEval C p w g := by
  have exactValue := expanded_eval_eq C p none w 0 (by simp) g
  simpa [AffinePiece.eval_fill, policyPiece] using exactValue

theorem context_at_cut [Fintype V] (C : Circuit V s) (p : MaxPolicy C) (h : Fin s) (w : V → ℝ) :
    (contextPiece C p h h).eval w = 0 ∧ contextScale C p h h = 1 := by
  have atCut : expandedPiece C p (some h) h = AffinePiece.coordinate none := by
    rw [expandedPiece]
    simp
  simp [contextPiece, contextScale, atCut, AffinePiece.coordinate, AffinePiece.forget, AffinePiece.eval]

theorem context_recovers_policy [Fintype V] (C : Circuit V s) (p : MaxPolicy C)
    (h g : Fin s) (w : V → ℝ) :
    (contextPiece C p h g).eval w + contextScale C p h g * (policyPiece C p h).eval w =
      (policyPiece C p g).eval w := by
  rw [policyPiece_eval C p w h, policyPiece_eval C p w g]
  have fill (j : Fin s) (same : some h = some j) : policyEval C p w h = policyEval C p w j :=
    congrArg (policyEval C p w) (Option.some.inj same)
  have exactValue := expanded_eval_eq C p (some h) w (policyEval C p w h) fill g
  simpa [AffinePiece.eval_fill, contextPiece, contextScale] using exactValue

/-- A policy context can take its cut value from a different policy. -/
theorem context_swap_le [Fintype V] (C : Circuit V s) (maxOnly : MaxOnly C)
    (p q : MaxPolicy C) (h g : Fin s) (w : V → ℝ) :
    (contextPiece C p h g).eval w + contextScale C p h g * (policyPiece C q h).eval w ≤ eval C w g := by
  rw [policyPiece_eval C q w h]
  have fill (j : Fin s) (same : some h = some j) : policyEval C q w h ≤ eval C w j := by
    rw [← Option.some.inj same]
    exact policyEval_le C maxOnly q w h
  have lower := expanded_eval_le C maxOnly p (some h) w (policyEval C q w h) fill g
  simpa [AffinePiece.eval_fill, contextPiece, contextScale] using lower

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators

variable {n : ℕ}

/-- Enable the P-edges on A and the Q-edges on B in a single block. -/
def swapMask (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (v : Input n 1) : ℝ :=
  if (v.2.1 ∈ A ∧ v.2.2 = P v.2.1) ∨ (v.2.1 ∈ B ∧ v.2.2 = Q v.2.1) then 1 else 0

theorem swapMask_binary (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (v : Input n 1) :
    swapMask P Q A B v = 0 ∨ swapMask P Q A B v = 1 := by
  unfold swapMask
  split <;> simp

def swapMatchedRows (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => (i ∈ A ∧ R i = P i) ∨ (i ∈ B ∧ R i = Q i)

theorem mem_swapMatchedRows {P Q R : Equiv.Perm (Fin n)} {A B : Finset (Fin n)} {i : Fin n} :
    i ∈ swapMatchedRows P Q R A B ↔ (i ∈ A ∧ R i = P i) ∨ (i ∈ B ∧ R i = Q i) := by
  simp [swapMatchedRows]

theorem score_swapMask (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    score (swapMask P Q A B) (fun _ => R) = ((swapMatchedRows P Q R A B).card : ℝ) := by
  simp only [score, Fin.sum_univ_one, swapMask]
  rw [← Finset.sum_filter]
  simp [swapMatchedRows]

def swapUsedQ (Q R : Equiv.Perm (Fin n)) (B : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i ∈ B ∧ R i = Q i

theorem mem_swapUsedQ {Q R : Equiv.Perm (Fin n)} {B : Finset (Fin n)} {i : Fin n} :
    i ∈ swapUsedQ Q R B ↔ i ∈ B ∧ R i = Q i := by
  simp [swapUsedQ]

def swapBoundary (P Q : Equiv.Perm (Fin n)) (J : Finset (Fin n)) : Finset (Fin n) :=
  (J.image fun i => P.symm (Q i)) \ J

/-- Missing rows include both those with neither an enabled P-edge nor a used
Q-edge and those whose P-column is taken by another row's used Q-edge. -/
theorem swap_missing_rows (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    let J := swapUsedQ Q R B
    (Aᶜ \ J) ∪ swapBoundary P Q J ⊆ (swapMatchedRows P Q R A B)ᶜ := by
  dsimp only
  intro j hj
  apply Finset.mem_compl.mpr
  intro matched
  have used := mem_swapMatchedRows.mp matched
  rcases Finset.mem_union.mp hj with absent | boundary
  · obtain ⟨outside, notUsed⟩ := Finset.mem_sdiff.mp absent
    exact used.elim (fun byP => Finset.mem_compl.mp outside byP.1)
      (fun byQ => notUsed (mem_swapUsedQ.mpr byQ))
  · obtain ⟨image, notUsed⟩ := Finset.mem_sdiff.mp boundary
    obtain ⟨i, usedI, returns⟩ := Finset.mem_image.mp image
    have sameColumn : P j = Q i := (congrArg P returns.symm).trans (P.apply_symm_apply _)
    rcases used with byP | byQ
    · have sameRow : j = i := R.injective
        (byP.2.trans (sameColumn.trans (mem_swapUsedQ.mp usedI).2.symm))
      exact notUsed (sameRow.symm ▸ usedI)
    · exact notUsed (mem_swapUsedQ.mpr byQ)

theorem swap_near_perfect_union (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (t : ℕ)
    (near : n - t ≤ (swapMatchedRows P Q R A B).card) :
    let J := swapUsedQ Q R B
    J ⊆ B ∧ ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t := by
  refine ⟨fun _ hi => (mem_swapUsedQ.mp hi).1, ?_⟩
  have missing : ((swapMatchedRows P Q R A B)ᶜ).card ≤ t := by
    rw [Finset.card_compl, Fintype.card_fin]
    omega
  exact (Finset.card_le_card (swap_missing_rows P Q R A B)).trans missing

theorem swap_near_perfect (P Q R : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) (t : ℕ)
    (near : n - t ≤ (swapMatchedRows P Q R A B).card) :
    let J := swapUsedQ Q R B
    J ⊆ B ∧ (Aᶜ \ J).card ≤ t ∧ (swapBoundary P Q J).card ≤ t := by
  obtain ⟨included, bound⟩ := swap_near_perfect_union P Q R A B t near
  exact ⟨included, (Finset.card_le_card Finset.subset_union_left).trans bound,
    (Finset.card_le_card Finset.subset_union_right).trans bound⟩

end PEqualNP.ResolutionCover.Assignment

namespace PEqualNP.ResolutionCover.Assignment

open scoped BigOperators
open AffineMonotone (Circuit MaxOnly eval)

variable {n s : ℕ}

/-- The chosen assignment edges whose scaled affine coefficient reaches the cutoff. -/
noncomputable def rowsAbove (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => cutoff ≤ scale * a.weight (0, (i, P i))

abbrev singleMask (P : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : Input n 1 → ℝ :=
  swapMask P P A ∅

private theorem singleMask_full (P : Equiv.Perm (Fin n)) :
    singleMask P Finset.univ = permutationMask (fun _ => P) := by
  funext v
  simp [swapMask, permutationMask, eq_comm]

private theorem piece_eval_single (a : AffinePiece (Input n 1)) (P : Equiv.Perm (Fin n))
    (A : Finset (Fin n)) :
    a.eval (singleMask P A) = a.bias + ∑ i ∈ A, a.weight (0, (i, P i)) := by
  classical
  rw [AffinePiece.eval, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_prod_type]
  congr 1
  calc
    _ = ∑ i : Fin n, if i ∈ A then a.weight (0, (i, P i)) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ A
      · rw [Finset.sum_eq_single (P i)]
        · simp [swapMask, hi]
        · intro j _ hj
          simp [swapMask, hi, hj]
        · simp
      · simp [swapMask, hi]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext i
      simp

/-- Trimming low coefficients on a permutation mask discards at most the
cutoff times the number of discarded rows, with any real bias. -/
theorem piece_trim_loss (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) (A : Finset (Fin n))
    (keeps : ∀ i ∉ A, scale * a.weight (0, (i, P i)) ≤ cutoff) :
    scale * (a.eval (permutationMask (fun _ => P)) - a.eval (singleMask P A))
      ≤ cutoff * ((Aᶜ).card : ℝ) := by
  classical
  rw [← singleMask_full, piece_eval_single, piece_eval_single]
  have split := Finset.sum_compl_add_sum A (fun i => a.weight (0, (i, P i)))
  rw [← split]
  have cancel : scale * ((a.bias +
      ((∑ i ∈ Aᶜ, a.weight (0, (i, P i))) + ∑ i ∈ A, a.weight (0, (i, P i)))) -
      (a.bias + ∑ i ∈ A, a.weight (0, (i, P i)))) =
      scale * (∑ i ∈ Aᶜ, a.weight (0, (i, P i))) := by ring
  rw [cancel, Finset.mul_sum]
  calc
    (∑ i ∈ Aᶜ, scale * a.weight (0, (i, P i))) ≤ ∑ _ ∈ Aᶜ, cutoff :=
      Finset.sum_le_sum fun i hi => keeps i (Finset.mem_compl.mp hi)
    _ = cutoff * ((Aᶜ).card : ℝ) := by simp [nsmul_eq_mul, mul_comm]

private theorem omitted_le (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (P : Equiv.Perm (Fin n)) {i : Fin n} (h : i ∉ rowsAbove a scale cutoff P) :
    scale * a.weight (0, (i, P i)) ≤ cutoff := by
  classical
  have fail : ¬ cutoff ≤ scale * a.weight (0, (i, P i)) := by
    simpa [rowsAbove] using h
  exact (lt_of_not_ge fail).le

private theorem trim_le_n (a : AffinePiece (Input n 1)) (scale cutoff : ℝ)
    (nonneg : 0 ≤ cutoff) (P : Equiv.Perm (Fin n)) :
    scale * (a.eval (permutationMask (fun _ => P)) -
      a.eval (singleMask P (rowsAbove a scale cutoff P))) ≤ cutoff * n := by
  have trim := piece_trim_loss a scale cutoff P (rowsAbove a scale cutoff P)
    (fun _ h => omitted_le a scale cutoff P h)
  apply trim.trans
  apply mul_le_mul_of_nonneg_left _ nonneg
  have cap : ((rowsAbove a scale cutoff P)ᶜ).card ≤ n := by
    simpa only [Fintype.card_fin] using ((rowsAbove a scale cutoff P)ᶜ).card_le_univ
  exact_mod_cast cap

private theorem single_le_swap (P Q : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    singleMask P A ≤ swapMask P Q A B ∧ singleMask Q B ≤ swapMask P Q A B := by
  constructor <;> intro v
  · by_cases on : v.2.1 ∈ A ∧ v.2.2 = P v.2.1
    · simp [swapMask, on]
    · simp only [singleMask, swapMask, on, Finset.notMem_empty, false_and, or_false, ite_false]
      split <;> norm_num
  · by_cases on : v.2.1 ∈ B ∧ v.2.2 = Q v.2.1
    · simp [swapMask, on]
    · simp only [singleMask, swapMask, on, Finset.notMem_empty, false_and, or_false, ite_false]
      split <;> norm_num

private theorem full_score (P : Equiv.Perm (Fin n)) :
    score (permutationMask (fun (_ : Fin 1) => P)) (fun _ => P) = (n : ℝ) := by
  simp [score, permutationMask, nsmul_eq_mul]

private theorem full_binary (P : Equiv.Perm (Fin n)) (v : Input n 1) :
    permutationMask (fun (_ : Fin 1) => P) v = 0 ∨
      permutationMask (fun (_ : Fin 1) => P) v = 1 := by
  unfold permutationMask
  split <;> simp

private theorem full_le_one (P : Equiv.Perm (Fin n)) :
    permutationMask (fun (_ : Fin 1) => P) ≤ (fun _ => (1 : ℝ)) := by
  intro v
  exact (full_binary P v).elim (fun h => h.trans_le zero_le_one) (fun h => h.le)

/-- An attaining affine term must give almost every edge of its permutation
a coefficient above any cutoff less than one. -/
theorem attaining_piece_row_deficit (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (P : Equiv.Perm (Fin n)) (p : MaxPolicy C)
    (hit : policyEval C p (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (cutoff : ℝ) :
    (1 - cutoff) * (((rowsAbove (policyPiece C p C.output) 1 cutoff P)ᶜ).card : ℝ)
      ≤ 2 * ε := by
  classical
  let a := policyPiece C p C.output
  let A := rowsAbove a 1 cutoff P
  have hin := (approx _ (full_binary P)).1 (fun _ => P)
  rw [full_score] at hin
  change (n : ℝ) ≤ eval C (permutationMask (fun _ => P)) C.output + ε at hin
  rw [← hit, ← policyPiece_eval] at hin
  obtain ⟨R, hR⟩ := (approx (singleMask P A) (swapMask_binary P P A ∅)).2
  have card_bound : (swapMatchedRows P P (R 0) A ∅).card ≤ A.card := by
    apply Finset.card_le_card
    intro i hi
    rcases mem_swapMatchedRows.mp hi with hit | hit
    · exact hit.1
    · exact (Finset.notMem_empty _ hit.1).elim
  have upper : a.eval (singleMask P A) ≤ (A.card : ℝ) + ε := by
    have below := policyEval_le C maxOnly p (singleMask P A) C.output
    rw [← policyPiece_eval] at below
    have Rconv : R = fun _ => R 0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
    rw [Rconv, score_swapMask] at hR
    have cast_bound : ((swapMatchedRows P P (R 0) A ∅).card : ℝ) ≤ (A.card : ℝ) :=
      Nat.cast_le.mpr card_bound
    exact below.trans (hR.trans (add_le_add cast_bound le_rfl))
  have trim := piece_trim_loss a 1 cutoff P A (fun _ h => omitted_le a 1 cutoff P h)
  rw [one_mul] at trim
  have card_split : ((Aᶜ).card : ℝ) + (A.card : ℝ) = n := by
    exact_mod_cast (by simp : (Aᶜ).card + A.card = n)
  change (1-cutoff) * ((Aᶜ).card : ℝ) ≤ 2*ε
  rw [sub_mul, one_mul]
  linarith only [hin, upper, trim, card_split]

/-- Replacing a gate's term in the smaller-scale context by its term from
the larger-scale context yields a near-perfect matching from retained edges. -/
theorem ordered_scale_swap_score (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (P Q : Equiv.Perm (Fin n)) (p q : MaxPolicy C) (h : Fin s)
    (hitP : policyEval C p (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (hitQ : policyEval C q (permutationMask (fun _ => Q)) C.output =
      eval C (permutationMask (fun _ => Q)) C.output)
    (order : contextScale C p h C.output ≤ contextScale C q h C.output)
    (cutoff : ℝ) (cutoff_nonneg : 0 ≤ cutoff) :
    let A := rowsAbove (contextPiece C p h C.output) 1 cutoff P
    let B := rowsAbove (policyPiece C q h) (contextScale C q h C.output) cutoff Q
    ∃ R : Equiv.Perm (Fin n),
      (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score (swapMask P Q A B) (fun _ => R) := by
  classical
  let A := rowsAbove (contextPiece C p h C.output) 1 cutoff P
  let B := rowsAbove (policyPiece C q h) (contextScale C q h C.output) cutoff Q
  let wP := permutationMask (fun (_ : Fin 1) => P)
  let wQ := permutationMask (fun (_ : Fin 1) => Q)
  let w := swapMask P Q A B
  let x := contextScale C p h C.output
  let y := contextScale C q h C.output
  let R₁ := contextPiece C p h C.output
  let R₂ := contextPiece C q h C.output
  let U₁ := policyPiece C p h
  let U₂ := policyPiece C q h
  have x_nonneg : 0 ≤ x := contextScale_nonneg C p h C.output
  have y_nonneg : 0 ≤ y := contextScale_nonneg C q h C.output
  have topP : (n : ℝ) ≤ R₁.eval wP + x * U₁.eval wP + ε := by
    have low := (approx wP (full_binary P)).1 (fun _ => P)
    rw [full_score] at low
    change (n : ℝ) ≤ eval C (permutationMask (fun _ => P)) C.output + ε at low
    rw [← hitP, ← policyPiece_eval, ← context_recovers_policy] at low
    exact low
  have topQ : (n : ℝ) ≤ R₂.eval wQ + y * U₂.eval wQ + ε := by
    have low := (approx wQ (full_binary Q)).1 (fun _ => Q)
    rw [full_score] at low
    change (n : ℝ) ≤ eval C (permutationMask (fun _ => Q)) C.output + ε at low
    rw [← hitQ, ← policyPiece_eval, ← context_recovers_policy] at low
    exact low
  have all_upper : eval C (fun _ => 1) C.output ≤ (n : ℝ) + ε := by
    obtain ⟨R, bound⟩ := (approx (fun _ => 1) (fun _ => Or.inr rfl)).2
    simpa [score, nsmul_eq_mul] using bound
  have reverse : R₂.eval wQ + y * U₁.eval wP ≤ (n : ℝ) + ε := by
    exact (add_le_add (R₂.eval_mono (full_le_one Q))
      (mul_le_mul_of_nonneg_left (U₁.eval_mono (full_le_one P)) y_nonneg)).trans
      ((context_swap_le C maxOnly q p h C.output (fun _ => 1)).trans all_upper)
  have local_bound : y * (U₁.eval wP - U₂.eval wQ) ≤ 2 * ε := by
    rw [mul_sub]
    linarith only [topQ, reverse]
  have ordered_bound : x * (U₁.eval wP - U₂.eval wQ) ≤ 2 * ε := by
    by_cases positive : 0 ≤ U₁.eval wP - U₂.eval wQ
    · exact (mul_le_mul_of_nonneg_right order positive).trans local_bound
    · exact (mul_nonpos_of_nonneg_of_nonpos x_nonneg (le_of_not_ge positive)).trans
        (by positivity)
  rw [mul_sub] at ordered_bound
  have Atrim := trim_le_n R₁ 1 cutoff cutoff_nonneg P
  rw [one_mul] at Atrim
  have Btrim := trim_le_n U₂ y cutoff cutoff_nonneg Q
  have Bordered : x * (U₂.eval wQ - U₂.eval (singleMask Q B)) ≤ cutoff * n := by
    have mono : singleMask Q B ≤ wQ := by
      change singleMask Q B ≤ permutationMask (fun _ => Q)
      rw [← singleMask_full Q]
      intro v
      by_cases edge : v.2.2 = Q v.2.1 <;> by_cases hi : v.2.1 ∈ B <;>
        simp [singleMask, swapMask, edge, hi]
    exact (mul_le_mul_of_nonneg_right order (sub_nonneg.mpr (U₂.eval_mono mono))).trans Btrim
  rw [mul_sub] at Bordered
  obtain ⟨R, upper⟩ := (approx w (swapMask_binary P Q A B)).2
  have lower : R₁.eval (singleMask P A) + x * U₂.eval (singleMask Q B) ≤
      score w R + ε := by
    apply le_trans _ ((context_swap_le C maxOnly p q h C.output w).trans upper)
    exact add_le_add (R₁.eval_mono (single_le_swap P Q A B).1)
      (mul_le_mul_of_nonneg_left (U₂.eval_mono (single_le_swap P Q A B).2) x_nonneg)
  have Rconv : R = fun _ => R 0 := by
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
  refine ⟨R 0, ?_⟩
  rw [← Rconv]
  change (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score w R
  change R₁.eval wP - R₁.eval (singleMask P A) ≤ cutoff * n at Atrim
  linarith only [topP, ordered_bound, Atrim, Bordered, lower]

/-- A common gate used by a family of attaining choices has a reference
permutation minimizing the context scale. The exchanged partial matchings
restrict every other member through an almost invariant row set. -/
theorem common_cut_boundary (C : Circuit (Input n 1) s) (maxOnly : MaxOnly C)
    (ε : ℝ) (error_nonneg : 0 ≤ ε)
    (approx : Approximates n 1 (fun w => eval C w C.output) ε)
    (S : Finset (Equiv.Perm (Fin n))) (nonempty : S.Nonempty)
    (choosePolicy : Equiv.Perm (Fin n) → MaxPolicy C) (h : Fin s)
    (hit : ∀ P ∈ S, policyEval C (choosePolicy P) (permutationMask (fun _ => P)) C.output =
      eval C (permutationMask (fun _ => P)) C.output)
    (cutoff : ℝ) (cutoff_nonneg : 0 ≤ cutoff) (t : ℕ)
    (radius : 4 * ε + 2 * cutoff * n < (t : ℝ) + 1) :
    ∃ P ∈ S, ∀ Q ∈ S,
      let A := rowsAbove (contextPiece C (choosePolicy P) h C.output) 1 cutoff P
      let B := rowsAbove (policyPiece C (choosePolicy Q) h) (contextScale C (choosePolicy Q) h C.output)
        cutoff Q
      ∃ J ⊆ B, ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t := by
  classical
  obtain ⟨P, memP, least⟩ := S.exists_min_image
    (fun P => contextScale C (choosePolicy P) h C.output) nonempty
  refine ⟨P, memP, fun Q memQ => ?_⟩
  let A := rowsAbove (contextPiece C (choosePolicy P) h C.output) 1 cutoff P
  let B := rowsAbove (policyPiece C (choosePolicy Q) h)
    (contextScale C (choosePolicy Q) h C.output) cutoff Q
  change ∃ J ⊆ B, ((Aᶜ \ J) ∪ swapBoundary P Q J).card ≤ t
  obtain ⟨R, near⟩ := ordered_scale_swap_score C maxOnly ε error_nonneg approx P Q
    (choosePolicy P) (choosePolicy Q) h (hit P memP) (hit Q memQ) (least Q memQ)
    cutoff cutoff_nonneg
  change (n : ℝ) - (4 * ε + 2 * cutoff * n) ≤ score (swapMask P Q A B) (fun _ => R) at near
  rw [score_swapMask] at near
  have distance : n < (swapMatchedRows P Q R A B).card + t + 1 := by
    exact_mod_cast (show (n : ℝ) < ((swapMatchedRows P Q R A B).card : ℝ) + (t : ℝ) + 1 by
      linarith only [near, radius])
  exact ⟨swapUsedQ Q R B, swap_near_perfect_union P Q R A B t (by omega)⟩

end PEqualNP.ResolutionCover.Assignment
