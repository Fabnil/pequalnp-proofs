import PartiteColorLoss
import PartiteWeightBoard

namespace PEqualNP.SparsePartite

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open Polytope (weightedScore point)
open MonotoneReal (binary bitValue)
open BinaryWeights (markedOneProjection markedOneProjection_binary)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k m c h s : ℕ} {U : Type} [Fintype U] {pairs : TestPairs k m U}

/-- Real monotone circuits may have any output outside the two promises. -/
def RealColorSeparates (pairs : TestPairs k m U) (c budget : ℕ) : Prop :=
  ∃ (t : ℕ) (D : MonotoneReal.Circuit U t), t ≤ budget ∧
    (∀ x, Feasible pairs x → D.eval (binary x) D.output = 1) ∧
    (∀ x, ColorObstruction pairs c x → D.eval (binary x) D.output = 0)

def RealColorLower (pairs : TestPairs k m U) (c L : ℕ) : Prop :=
  ∀ budget, RealColorSeparates pairs c budget → L ≤ budget

theorem projected_partite_color_caps (M : PartiteMarkedBoard pairs h)
    (F : (↥M.board → ℝ) → ℝ) (ε : ℝ) (cPos : 0 < c)
    (approx : BinaryWeights.Approximates M.board F ε) (x : U → Bool) :
    let value := F (fun v => (markedOneProjection M.mark v).elim id (binary x))
    (Feasible pairs x → (M.q : ℝ) - ε ≤ value) ∧
    (ColorObstruction pairs c x → value ≤ (M.q : ℝ) - CliqueValue.colorDeficit k c + ε) := by
  let w : ↥M.board → ℝ := fun v => (markedOneProjection M.mark v).elim id (binary x)
  have binaryWeights (e : U) : binary x e = 0 ∨ binary x e = 1 := by
    change bitValue (x e) = 0 ∨ bitValue (x e) = 1
    cases x e <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := approx w (markedOneProjection_binary M.mark (binary x) binaryWeights)
  have coverScore (b : ↥M.board → Bool) (valid : ProofComplexity.Satisfies b (perfectCNF M.board))
      (choice : Fin k → Fin m) (reads : ∀ e, b (M.mark e) = fill pairs choice (signal e)) :
      weightedScore w (point b) = (M.q : ℝ) - ((lostTests pairs x choice).card : ℝ) := by
    dsimp only [w]
    rw [partite_projected_score M (binary x) b valid choice reads, sum_lostTests]
  change (Feasible pairs x → (M.q : ℝ)-ε ≤ F w) ∧
    (ColorObstruction pairs c x → F w ≤ (M.q : ℝ)-CliqueValue.colorDeficit k c+ε)
  constructor
  · intro feasible
    obtain ⟨choice, none⟩ := feasible_lostTests_zero pairs x feasible
    obtain ⟨b, valid, reads⟩ := M.lifts choice
    have bound := lower b valid
    rw [coverScore b valid choice reads, none, Nat.cast_zero, sub_zero] at bound
    linarith only [bound]
  · intro colored
    obtain ⟨b, valid, bound⟩ := upper
    obtain ⟨choice, reads⟩ := M.reads b valid
    rw [coverScore b valid choice reads] at bound
    have loss := color_lostTests_lower pairs x choice colored cPos
    linarith only [bound, loss]

/-- Specialization removes all unmarked input coordinates before affine
compression. One more gate suffices for the score threshold. -/
theorem partite_color_separator_of_board (M : PartiteMarkedBoard pairs h) (C : AffineMonotone.Circuit ↥M.board s)
    (ε : ℝ) (cPos : 0 < c) (gap : 2*ε < CliqueValue.colorDeficit k c)
    (approx : BinaryWeights.Approximates M.board (fun w => AffineMonotone.eval C w C.output) ε) :
    RealColorSeparates pairs c (ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card+1) := by
  let σ := markedOneProjection M.mark
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projects (w : U → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun v => (σ v).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  let θ := (M.q : ℝ) - CliqueValue.colorDeficit k c / 2
  refine ⟨t+1, D.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x feasible
    have caps := projected_partite_color_caps M _ ε cPos approx x
    have above : θ ≤ D.eval (binary x) D.output := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.1 feasible, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have caps := projected_partite_color_caps M _ ε cPos approx x
    have below : D.eval (binary x) D.output < θ := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.2 colored, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

/-- The sparse partite board transports a color gap using only the marked tests. -/
theorem sparse_partite_color_family (pairs : TestPairs k m U) (kPos : 0 < k) (mPos : 0 < m)
    (h c L : ℕ) (hTwo : 2 ≤ h) (cPos : 0 < c) (lower : RealColorLower pairs c L) :
    ∃ (B : Finset Triple) (q : ℕ),
      2*k*m+k+Fintype.card U ≤ B.card ∧ B.card ≤ 294*2^h*(11*k*m+3*k+8*Fintype.card U) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ),
        2*ε < CliqueValue.colorDeficit k c →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget (Fintype.card U) C.nonlinearGates.card+1 := by
  obtain ⟨M⟩ := sparse_partite_marked_board pairs kPos mPos h hTwo
  exact ⟨M.board, M.q, M.lower, M.size, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced,
    fun _ C ε gap approx => lower _ (partite_color_separator_of_board M C ε cPos gap approx)⟩

end PEqualNP.SparsePartite
