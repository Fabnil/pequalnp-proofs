import AffineMonotoneCuts

namespace PEqualNP.ResolutionCover.AffineMonotone

open scoped BigOperators

variable {V : Type} {s j : ℕ}

noncomputable def Gate.constant (c : ℝ) : Gate V j :=
  .affine c (fun _ => 0) (fun _ => le_rfl)

noncomputable def Gate.scale (c : ℝ) (nonneg : 0 ≤ c) (p : Fin j) : Gate V j :=
  .affine 0 (fun i => if i = p then c else 0) (by
    intro i
    split
    · exact nonneg
    · exact le_rfl)

noncomputable def Gate.add (l r : Fin j) : Gate V j :=
  .affine 0 (fun i => (if i = l then 1 else 0) + (if i = r then 1 else 0)) (by
    intro i
    exact add_nonneg (by split <;> norm_num) (by split <;> norm_num))

noncomputable def Gate.maximum (l r : Fin j) : Gate V j :=
  .nonlinear (fun p => max p.1 p.2) (fun _ _ le => max_le_max le.1 le.2) l r

noncomputable def Gate.minimum (l r : Fin j) : Gate V j :=
  .nonlinear (fun p => min p.1 p.2) (fun _ _ le => min_le_min le.1 le.2) l r

theorem eval_constant (C : Circuit V s) (w : V → ℝ) (g : Fin s) (c : ℝ)
    (gate : C.gates g = .constant c) : eval C w g = c := by
  rw [eval, gate]
  simp [Gate.constant]

theorem eval_scale (C : Circuit V s) (w : V → ℝ) (g : Fin s) (c : ℝ)
    (nonneg : 0 ≤ c) (p : Fin g.val) (gate : C.gates g = .scale c nonneg p) :
    eval C w g = c * eval C w (child g p) := by
  rw [eval, gate]
  simp [Gate.scale, ite_mul]

theorem eval_add (C : Circuit V s) (w : V → ℝ) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .add l r) :
    eval C w g = eval C w (child g l) + eval C w (child g r) := by
  rw [eval, gate]
  simp [Gate.add, add_mul, Finset.sum_add_distrib, ite_mul]

theorem eval_maximum (C : Circuit V s) (w : V → ℝ) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .maximum l r) :
    eval C w g = max (eval C w (child g l)) (eval C w (child g r)) := by
  rw [eval, gate]
  rfl

theorem eval_minimum (C : Circuit V s) (w : V → ℝ) (g : Fin s)
    (l r : Fin g.val) (gate : C.gates g = .minimum l r) :
    eval C w g = min (eval C w (child g l)) (eval C w (child g r)) := by
  rw [eval, gate]
  rfl

end PEqualNP.ResolutionCover.AffineMonotone
