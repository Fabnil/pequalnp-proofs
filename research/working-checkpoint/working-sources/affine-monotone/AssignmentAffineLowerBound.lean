import AssignmentBinaryGap

namespace PEqualNP.ResolutionCover.Assignment

open PEqualNP.MonotoneMatching (Edge)

/-- An assignment approximation on binary objectives would separate perfect
matchings from Hall-deficient graphs after one threshold. -/
theorem assignment_affine_monotone_lower_bound (n r : ℕ) (ε : ℝ) (gap : 2*ε < (r : ℝ)) (L : ℕ)
    (hard : ∀ t (f : (Edge n → Bool) → Bool), MonotoneRealDecides (Edge n) t f →
      (∀ x, UndirectedPerfect x → f x = true) → (∀ x, HallDeficient x → f x = false) → L ≤ t)
    (s : ℕ) (C : AffineMonotone.Circuit (Input n r) s)
    (approx : Approximates n r (fun w => AffineMonotone.eval C w C.output) ε) :
    L ≤ 2*(C.nonlinearGates.card+1)*(r*(n*n)+C.nonlinearGates.card+1)+1 := by
  classical
  obtain ⟨t, D, cost, equal⟩ := AffineMonotone.compress_to_monotone_real C
  have same : (fun w => D.eval w D.output) = (fun w => AffineMonotone.eval C w C.output) := funext equal
  have approxD : Approximates n r (fun w => D.eval w D.output) ε := by
    rw [same]
    exact approx
  obtain ⟨positive, negative⟩ := assignment_threshold n r (fun w => D.eval w D.output) ε gap approxD
  let θ := (r : ℝ)*(n : ℝ)-(r : ℝ)/2
  let f (x : Edge n → Bool) : Bool :=
    decide (θ ≤ D.eval (MonotoneReal.inputWeights (inputWires n r) x) D.output)
  have decides : MonotoneRealDecides (Edge n) (t+1) f := by
    apply MonotoneReal.project_threshold_decides D (inputWires n r) θ f
    intro x
    simp [f]
  have bound : L ≤ t+1 := by
    apply hard _ f decides
    · intro x yes
      have above : θ ≤ D.eval (MonotoneReal.inputWeights (inputWires n r) x) D.output := positive x yes
      simp [f, above]
    · intro x no
      have below : D.eval (MonotoneReal.inputWeights (inputWires n r) x) D.output < θ := negative x no
      simp [f, not_le_of_gt below]
  have budget : t ≤ 2*(C.nonlinearGates.card+1)*(r*(n*n)+C.nonlinearGates.card+1) := by
    simpa only [ScaledMaxPlus.compressionBudget, Fintype.card_prod, Fintype.card_fin] using cost
  exact bound.trans (Nat.add_le_add_right budget 1)

end PEqualNP.ResolutionCover.Assignment
