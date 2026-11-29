import ZeroMarkedScore

namespace PEqualNP.ResolutionCover.BinaryWeights

open PEqualNP.ProofComplexity (Satisfies)
open PerfectCover (Triple perfectCNF)
open Polytope (point weightedScore)

/-- Relative error on the maximum perfect-cover weight for every binary weight vector. -/
def RelativeApproximates (B : Finset Triple) (F : (↥B → ℝ) → ℝ) (η : ℝ) : Prop :=
  ∀ w, (∀ t, w t = 0 ∨ w t = 1) →
    (∀ b, Satisfies b (perfectCNF B) → (1-η)*weightedScore w (point b) ≤ F w) ∧
    ∃ b, Satisfies b (perfectCNF B) ∧ F w ≤ (1+η)*weightedScore w (point b)

end PEqualNP.ResolutionCover.BinaryWeights

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.ResolutionCover
open Polytope (point weightedScore)
open MonotoneReal (binary bitValue)
open BinaryWeights (RelativeApproximates markedZeroProjection markedZeroProjection_binary)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k c m h s : ℕ} {N : Fin k → Finset (Fin c)}

/-- The projected scores range up to the number of intersecting part pairs. -/
theorem relative_projected_color_caps (M : PartiteMarkedBoard (pairs N m) h)
    (F : (↥M.board → ℝ) → ℝ) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (approx : RelativeApproximates M.board F η) (x : Test N m → Bool) :
    let value := F (fun t => (markedZeroProjection M.mark t).elim id (binary x))
    let I := (collisionPairCount N : ℝ)
    (Feasible (pairs N m) x → (1-η)*I ≤ value) ∧
    (ColorObstruction (pairs N m) c x → value ≤ (1+η)*(I-CliqueValue.colorDeficit k c)) := by
  let w : ↥M.board → ℝ := fun t => (markedZeroProjection M.mark t).elim id (binary x)
  have bits (e : Test N m) : binary x e = 0 ∨ binary x e = 1 := by
    change bitValue (x e) = 0 ∨ bitValue (x e) = 1
    cases x e <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := approx w (markedZeroProjection_binary M.mark (binary x) bits)
  have coverScore (b : ↥M.board → Bool) (choice : Fin k → Fin m)
      (reads : ∀ e, b (M.mark e) = fill (pairs N m) choice (signal e)) :
      weightedScore w (point b) = (collisionPairCount N : ℝ) - (lostTests (pairs N m) x choice).card :=
    zero_projected_partite_score N m M x b choice reads
  constructor
  · intro yes
    obtain ⟨choice, zero⟩ := feasible_lostTests_zero (pairs N m) x yes
    obtain ⟨b, valid, reads⟩ := M.lifts choice
    have bound := lower b valid
    rw [coverScore b choice reads, zero, Nat.cast_zero, sub_zero] at bound
    exact bound
  · intro no
    obtain ⟨b, valid, bound⟩ := upper
    obtain ⟨choice, reads⟩ := M.reads b valid
    rw [coverScore b choice reads] at bound
    exact bound.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (color_lostTests_lower (pairs N m) x choice no cPos) _)
      (by linarith only [etaNonneg]))

theorem relative_partite_color_separator (M : PartiteMarkedBoard (pairs N m) h)
    (C : AffineMonotone.Circuit ↥M.board s) (η : ℝ) (etaNonneg : 0 ≤ η) (cPos : 0 < c)
    (gap : 2*η*(collisionPairCount N : ℝ) < CliqueValue.colorDeficit k c)
    (approx : RelativeApproximates M.board (fun w => AffineMonotone.eval C w C.output) η) :
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card+1) := by
  let I := (collisionPairCount N : ℝ)
  let δ := CliqueValue.colorDeficit k c
  let low := (1+η)*(I-δ)
  let high := (1-η)*I
  have δpos : 0 < δ := (mul_nonneg (mul_nonneg (by norm_num) etaNonneg)
    (Nat.cast_nonneg (collisionPairCount N))).trans_lt gap
  have margins : low < high := by
    change 2*η*I < δ at gap
    dsimp only [low, high]
    have product : 0 ≤ η*δ := mul_nonneg etaNonneg δpos.le
    nlinarith only [gap, product]
  let θ := (low+high)/2
  let σ := markedZeroProjection M.mark
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have project (w : Test N m → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun j => (σ j).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  refine ⟨t+1, D.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x feasible
    have bound := (relative_projected_color_caps M _ η etaNonneg cPos approx x).1 feasible
    have above : θ ≤ D.eval (binary x) D.output := by
      rw [project]
      exact (show θ ≤ high by dsimp only [θ]; linarith only [margins]).trans bound
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have bound := (relative_projected_color_caps M _ η etaNonneg cPos approx x).2 colored
    have below : D.eval (binary x) D.output < θ := by
      rw [project]
      exact bound.trans_lt (show low < θ by dsimp only [θ]; linarith only [margins])
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

end PEqualNP.SparsePartite.Collision
