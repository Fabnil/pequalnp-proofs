import RobustAssignmentPolicies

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
