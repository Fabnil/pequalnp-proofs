import CliqueColorGap
import CliqueWeightProjection

namespace PEqualNP.ResolutionCover.CliqueValue

open PEqualNP.MonotoneMatching (Edge IsClique)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary bitValue)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output
  specializeAffine_nonlinearGates)

variable {n h c s : ℕ} {k : Fin (n+1)}

/-- The guaranteed missing-edge count in any size-`k` selection of a
`c`-colorable graph, stated before rounding to an integer. -/
noncomputable def colorDeficit (k c : ℕ) : ℝ := ((k : ℝ)^2 / (c : ℝ) - k) / 2

/-- A promised separator has Boolean output on the two promises. Its
intermediate gates may compute any unary or binary nondecreasing real functions. -/
def RealSeparates (k : Fin (n+1)) (c budget : ℕ) : Prop :=
  ∃ (t : ℕ) (D : MonotoneReal.Circuit (Edge n) t), t ≤ budget ∧
    (∀ x, (∃ S, IsClique k x S) → D.eval (binary x) D.output = 1) ∧
    (∀ x, Colored c x → D.eval (binary x) D.output = 0)

def RealLower (k : Fin (n+1)) (c L : ℕ) : Prop :=
  ∀ budget, RealSeparates k c budget → L ≤ budget

theorem projected_clique_color_caps (M : MarkedBoard k h)
    (F : (↥M.board → ℝ) → ℝ) (ε : ℝ) (cPos : 0 < c)
    (approx : BinaryWeights.Approximates M.board F ε) (x : Edge n → Bool) :
    let value := F (fun t => (markedWeightProjection M t).elim id (binary x))
    ((∃ S, IsClique k x S) → (M.q : ℝ) - ε ≤ value) ∧
    (Colored c x → value ≤ (M.q : ℝ) - colorDeficit k.val c + ε) := by
  have weights (e : Edge n) : binary x e = 0 ∨ binary x e = 1 := by
    change bitValue (x e) = 0 ∨ bitValue (x e) = 1
    cases x e <;> simp [bitValue]
  obtain ⟨lower, upper⟩ := clique_approximates_of_board M F ε approx (binary x) weights
  constructor
  · rintro ⟨S, clique⟩
    have bound := lower S clique.1
    rw [score_of_isClique clique] at bound
    linarith only [bound]
  · intro colored
    obtain ⟨S, size, bound⟩ := upper
    have deficit : colorDeficit k.val c ≤ cliqueScore k.val - score (binary x) S :=
      color_gap x S colored size cPos
    linarith only [bound, deficit]

/-- Projecting the raw weights first makes the compilation budget depend on
the number of possible graph edges. Add one gate to threshold the output. -/
theorem clique_color_separator_of_board (M : MarkedBoard k h) (C : AffineMonotone.Circuit ↥M.board s)
    (ε : ℝ) (cPos : 0 < c) (gap : 2*ε < colorDeficit k.val c)
    (approx : BinaryWeights.Approximates M.board (fun w => AffineMonotone.eval C w C.output) ε) :
    RealSeparates k c (ScaledMaxPlus.compressionBudget (n.choose 2) C.nonlinearGates.card+1) := by
  let σ := markedWeightProjection M
  let C' := specializeAffine C σ
  obtain ⟨t, D, size, same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (n.choose 2) C.nonlinearGates.card := by
    simpa only [C', edgeCard, specializeAffine_nonlinearGates] using size
  have projects (w : Edge n → ℝ) :
      D.eval w D.output = AffineMonotone.eval C (fun t => (σ t).elim id w) C.output := by
    rw [same]
    simpa only [C', specializeAffine_output] using specializeAffine_eval C σ w C.output
  let θ := (M.q : ℝ) - colorDeficit k.val c / 2
  refine ⟨t+1, D.withThreshold θ, Nat.add_le_add_right size' 1, ?_, ?_⟩
  · intro x clique
    have caps := projected_clique_color_caps M _ ε cPos approx x
    have above : θ ≤ D.eval (binary x) D.output := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.1 clique, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left above]
  · intro x colored
    have caps := projected_clique_color_caps M _ ε cPos approx x
    have below : D.eval (binary x) D.output < θ := by
      rw [projects]
      dsimp only [θ, σ]
      linarith only [caps.2 colored, gap]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt below)]

/-- One sparse, balanced 3DM board suffices for every error allowed by the
clique-coloring gap. The lower bound on the promised real separator is explicit. -/
theorem clique_color_degree_three_family (k : Fin (n+1)) (h c L : ℕ) (hTwo : 2 ≤ h) (cPos : 0 < c)
    (lower : RealLower k c L) :
    ∃ (B : Finset Triple) (q : ℕ),
      n.choose 2 ≤ B.card ∧ B.card ≤ 5880*2^h*(n+1)^2 ∧ NoShort h B ∧
      (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (s : ℕ) (C : AffineMonotone.Circuit ↥B s) (ε : ℝ), 2*ε < colorDeficit k.val c →
        BinaryWeights.Approximates B (fun w => AffineMonotone.eval C w C.output) ε →
        L ≤ ScaledMaxPlus.compressionBudget (n.choose 2) C.nonlinearGates.card+1 := by
  obtain ⟨M⟩ := clique_marked_weight_board k h hTwo
  have marks : n.choose 2 ≤ M.board.card := by
    simpa only [edgeCard, Fintype.card_coe] using Fintype.card_le_of_embedding M.mark
  exact ⟨M.board, M.q, marks, M.size, M.girth, M.degree, M.satisfiable, M.qPos, M.balanced,
    fun _ C ε gap approx => lower _ (clique_color_separator_of_board M C ε cPos gap approx)⟩

end PEqualNP.ResolutionCover.CliqueValue
