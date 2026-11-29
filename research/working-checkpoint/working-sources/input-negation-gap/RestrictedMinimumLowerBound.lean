import RestrictedScore
import ConstantNegatedInputs

namespace PEqualNP.SparsePartite.Collision

open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.ResolutionCover
open PerfectCover (Triple perfectCNF)
open MonotoneReal (binary bitValue reflect_shifted_input)
open BinaryWeights (MinimumFactorApproximates minimumProbe complementedInputs
  fixedComplementWires fixedComplementWires_eval)
open Assignment (specializeAffine specializeAffine_eval specializeAffine_output specializeAffine_nonlinearGates)

variable {k c m M h s : ℕ} {N : Fin k → Finset (Fin c)}

theorem restricted_minimum_caps (B : PickTestBoard (pairs N M) h) (j : Fin k → (Fin m ↪ Fin M))
    (F : (↥B.board → ℝ) → ℝ) (factor : ℝ) (gap : 0 < CliqueValue.colorDeficit k c)
    (approx : MinimumFactorApproximates B.board F 0 1 factor) (x : Test N m → Bool) :
    (Feasible (pairs N m) x → F (domainBoardWeight B j x) ≤ 0) ∧
    (ColorObstruction (pairs N m) c x → 1 ≤ F (domainBoardWeight B j x)) := by
  obtain ⟨upper, lower⟩ := approx (domainBoardWeight B j x) (by
    simpa only [zero_add] using domainBoardWeight_binary B j x)
  constructor
  · intro yes
    obtain ⟨b, valid, score⟩ := domain_score_zero B j x yes
    simpa only [score, mul_zero] using upper b valid
  · intro no
    obtain ⟨b, valid, bound⟩ := lower
    exact (domain_score_ge_one B j x b valid no gap).trans bound

/-- Marked tests in the restricted domain remain the only variable wires. -/
theorem restricted_minimum_color_separator (B : PickTestBoard (pairs N M) h)
    (j : Fin k → (Fin m ↪ Fin M)) (bad : Finset ↥B.board)
    (avoids : ∀ e : Test N m, B.mark (.inr (embedTests N j e)) ∉ bad)
    (gap : 0 < CliqueValue.colorDeficit k c)
    (C : AffineMonotone.Circuit (↥B.board ⊕ ↥bad) s) (factor : ℝ)
    (approx : MinimumFactorApproximates B.board
      (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output) 0 1 factor) :
    let u := Fintype.card (Test N m)
    RealColorSeparates (pairs N m) c
      (ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2) := by
  let σ := domainBoardWires B j
  let τ := fixedComplementWires σ bad
  let C' := specializeAffine C τ
  let F := fun w => AffineMonotone.eval C (complementedInputs bad w) C.output
  obtain ⟨t,D,size,same⟩ := AffineMonotone.compress_to_monotone_real C'
  have size' : t ≤ ScaledMaxPlus.compressionBudget (Fintype.card (Test N m)) C.nonlinearGates.card := by
    simpa only [C', specializeAffine_nonlinearGates] using size
  have projection (w : Test N m → ℝ) :
      D.eval w D.output = F (fun v => (σ v).elim id w) := by
    rw [same]
    have original := specializeAffine_eval C τ w C.output
    have sameWeights : (fun j => (τ j).elim id w) =
        complementedInputs bad (fun v => (σ v).elim id w) :=
      fixedComplementWires_eval σ bad (domainWires_constant_on B j bad avoids) w
    rw [sameWeights] at original
    simpa only [F, C', specializeAffine_output] using original
  obtain ⟨v,E,extra,reflects⟩ := reflect_shifted_input D 0 1 (by norm_num)
  have value (x : Test N m → Bool) :
      E.eval (binary x) E.output = -(F (domainBoardWeight B j x)) := by
    rw [reflects x]
    have inputs : (fun u => 0 + 1*bitValue (!(x u))) = minimumProbe 0 1 x := rfl
    rw [inputs, projection]
    rfl
  let θ := (-1/2 : ℝ)
  refine ⟨v+1,E.withThreshold θ,by omega,?_,?_⟩
  · intro x yes
    have upper := (restricted_minimum_caps B j F factor gap approx x).1 yes
    have accepts : θ ≤ E.eval (binary x) E.output := by
      rw [value x]
      dsimp only [θ]
      linarith only [upper]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_left accepts]
  · intro x no
    have lower := (restricted_minimum_caps B j F factor gap approx x).2 no
    have rejects : E.eval (binary x) E.output < θ := by
      rw [value x]
      dsimp only [θ]
      linarith only [lower]
    simp only [MonotoneReal.eval_withThreshold, MonotoneReal.threshold, ite_eq_right (not_le_of_gt rejects)]

private noncomputable def badTests (B : PickTestBoard (pairs N M) h) (bad : Finset ↥B.board) :
    Finset (Test N M) := by
  classical
  exact Finset.univ.filter (fun e => B.mark (.inr e) ∈ bad)

private theorem badTests_card (B : PickTestBoard (pairs N M) h) (bad : Finset ↥B.board) :
    (badTests B bad).card ≤ bad.card := by
  classical
  let into : ↥(badTests B bad) → ↥bad := fun e =>
    ⟨B.mark (.inr e.val), (Finset.mem_filter.mp e.property).2⟩
  have injective : Function.Injective into := by
    intro e f same
    apply Subtype.ext
    apply Sum.inr.inj
    exact B.mark.injective (congrArg Subtype.val same)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective into injective

/-- A single fixed board tolerates every set of at most `p` complemented
input coordinates, and every finite minimum-value factor on binary weights. -/
theorem minimum_family_with_input_complements (N : Fin (2*c) → Finset (Fin c)) (m p h L : ℕ)
    (cPos : 0 < c) (mPos : 0 < m) (hTwo : 2 ≤ h) (lower : ListLower N m L) :
    let u := collisionPairCount N*m*m
    let wide := m+p
    let uWide := collisionPairCount N*wide*wide
    ∃ (B : Finset Triple) (q : ℕ),
      4*c*wide+2*c+uWide ≤ B.card ∧ B.card ≤ 294*2^h*(22*c*wide+6*c+8*uWide) ∧
      NoShort h B ∧ (∀ i j, (degreeFiber B i j).card ≤ 3) ∧ Satisfiable (perfectCNF B) ∧
      0 < q ∧ (∀ i : Fin 3, (B.image (fun t => t i)).card = q) ∧
      ∀ (bad : Finset ↥B), bad.card ≤ p →
        ∀ (s : ℕ) (C : AffineMonotone.Circuit (↥B ⊕ ↥bad) s) (factor : ℝ),
          MinimumFactorApproximates B (fun w => AffineMonotone.eval C (complementedInputs bad w) C.output)
            0 1 factor →
          L ≤ ScaledMaxPlus.compressionBudget u C.nonlinearGates.card+2*u+2 := by
  classical
  let wide := m+p
  obtain ⟨B⟩ := pick_test_board (pairs N wide) (by omega) (by dsimp only [wide]; omega) h hTwo
  have source := list_lower_of_color_separator N m L lower
  have gap : 0 < CliqueValue.colorDeficit (2*c) c := by
    rw [balanced_color_deficit cPos]
    exact_mod_cast cPos
  refine ⟨B.board,B.q,?_,?_,B.girth,B.degree,B.satisfiable,B.qPos,B.balanced,?_⟩
  · simpa only [wide, card_test, ← Nat.mul_assoc] using pick_test_lower B
  · simpa only [wide, card_test, ← Nat.mul_assoc] using pick_test_size B
  · intro bad few _ C factor approx
    have atMost := (badTests_card B bad).trans few
    have room : m+(badTests B bad).card ≤ wide := by dsimp only [wide]; omega
    obtain ⟨j, unused⟩ := exists_embedding_avoiding_tests N (badTests B bad) room
    have avoids (e : Test N m) : B.mark (.inr (embedTests N j e)) ∉ bad := by
      intro marked
      exact unused e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, marked⟩)
    have bound := source _ (restricted_minimum_color_separator B j bad avoids gap C factor approx)
    simpa only [card_test] using bound

end PEqualNP.SparsePartite.Collision
