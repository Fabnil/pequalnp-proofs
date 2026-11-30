import ThresholdLength
import MaximumByThreshold
import BooleanRealLift
import ExplicitRealSum
import AmplifiedCliqueTransfer
import PEqualNP.MetaComplexity.L019

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Search (KSAT)
open PerfectCover (Triple perfectCNF)
open ExplicitReal ExplicitReal.BooleanLift ThresholdCNF BinaryWeights
open MonotoneReal (bitValue)
open Polynomial

/-- Convert a polynomial gate bound for the project's width-three satisfiability
language into exact optimization for all satisfiable degree-three boards. -/
theorem exact_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ B : Finset Triple,
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : ExplicitReal.Circuit ↥B s),
        DescriptionBound C (p.eval B.card) ∧
          ApproximatesOneTwo B (fun w => eval C w C.output) 0 := by
  classical
  obtain ⟨q, decides⟩ := small
  let R : Polynomial ℕ := (25*X^2+15*X+1)*(12*X+38)
  let S := 2*(R+R+1+q.comp R)
  let P := (X+X)*(S+3)+1
  refine ⟨P, ?_⟩
  intro B degree possible
  let n := Fintype.card ↥B
  let length := (wordLayout (boardBase B)).length
  obtain ⟨f, membership, gate⟩ := (L019 q.eval (KSAT 3)).mp decides length
  let binary (w : ↥B → ℝ) := ∀ t, w t = 1 ∨ w t = 2
  have separate (k : Pulse n) :
      ∃ (s : ℕ) (D : ExplicitReal.Circuit ↥B s), DescriptionBound D (S.eval B.card) ∧
        ∀ w, binary w → eval D w D.output = thresholdValue B (decodeWeights w) k := by
    have wordLen : (boardProjection B k).length = length := boardProjection_length B k
    let taps (i : Fin length) : Bool ⊕ ↥B :=
      (boardProjection B k)[i.val]'(by simp [wordLen])
    have inputList : List.ofFn taps = boardProjection B k := by
      have byLength (a : List (Bool ⊕ ↥B)) (m : ℕ) (same : a.length=m) :
          List.ofFn (fun i : Fin m => a[i.val]'(by simp [same])) = a := by
        subst m
        exact List.ofFn_getElem
      exact byLength _ length wordLen
    have encode (x : ↥B → Bool) :
        List.ofFn (tappedBits taps x) = boardThresholdWord B x k := by
      change List.ofFn (Sum.elim id x ∘ taps) = _
      rw [← List.map_ofFn, inputList, boardProjection_word]
    obtain ⟨s, D, desc, reads⟩ := exists_rational_lift_of_hasCircuitSize taps gate
    have univLength := boardProjection_length_le B degree k
    rw [wordLen] at univLength
    have lenCap : length ≤ R.eval B.card := by
      simpa [R, wordLengthCap, Polynomial.eval_mul, Polynomial.eval_pow] using univLength
    have qCap : q.eval length ≤ q.eval (R.eval B.card) := polynomial_eval_mono q lenCap
    have budget : 2*(length+length+1+q.eval length) ≤ S.eval B.card := by
      simp [S, Polynomial.eval_mul, Polynomial.eval_comp]
      omega
    refine ⟨s, D, ⟨desc.gates.trans budget, desc.references.trans budget,
      desc.denominatorBits.trans budget, fun a ha =>
        (desc.numeratorAbs a ha).trans (Nat.pow_le_pow_right (by decide) budget)⟩, ?_⟩
    intro w allowed
    have accepts := membership (tappedBits taps (decodeWeights w))
    rw [encode] at accepts
    have query := accepts.trans (board_ksat_iff_threshold B degree (decodeWeights w) k)
    rw [reads w allowed, bitValue, thresholdValue, if_congr query rfl rfl]
  obtain ⟨s, C, desc, reads⟩ := exists_circuit_sum (n+n) (S.eval B.card)
    (fun k w => thresholdValue B (decodeWeights w) k) binary separate
  have cap : P.eval B.card = (n+n)*(S.eval B.card+3)+1 := by
    simp [P, n, Polynomial.eval_mul]
  refine ⟨s, C, cap.symm ▸ desc, ?_⟩
  apply approximatesOneTwo_zero_of_threshold_sum B possible
  intro x
  let w : ↥B → ℝ := fun t => if x t then 2 else 1
  have correct : decodeWeights w = x := by
    funext t
    cases hx : x t <;> norm_num [decodeWeights, w, hx]
  have allowed : binary w := by
    intro t
    cases hx : x t <;> simp [w, hx]
  simpa only [correct] using reads w allowed

theorem root_error_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, OneTwoRootErrorOptimizers p := by
  obtain ⟨p, exacts⟩ := exact_optimizers_of_ksat3_in_PPoly small
  refine ⟨p, ?_⟩
  intro B _ degree allowed
  obtain ⟨s, C, desc, optimum⟩ := exacts B degree allowed
  exact ⟨s, C, 0, desc, by norm_num, optimum⟩

end PEqualNP.ResolutionCover.RationalSimulation
