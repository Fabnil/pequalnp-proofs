import MaxAffineBooleanLift
import ExactOptimizerConverse
import BalancedAffineLowerBound

namespace PEqualNP.ResolutionCover.ExplicitReal

open RationalSimulation (DescriptionBound)
open scoped BigOperators

private theorem BinaryMaxAffine.add {V : Type} {s t : ℕ}
    {P : Circuit V s} {Q : Circuit V t}
    (left : BinaryMaxAffine P) (right : BinaryMaxAffine Q) : BinaryMaxAffine (P.add Q) := by
  intro g
  refine Fin.addCases (motive := fun i => ((P.add Q).gates i).IsBinaryMaxAffine) ?_ ?_ g
  · intro i
    refine Fin.addCases (motive := fun j => ((P.add Q).gates (j.castAdd 1)).IsBinaryMaxAffine)
      ?_ ?_ i
    · intro j
      simpa only [Circuit.add, Fin.addCases_left] using left j
    · intro j
      have admissible := right j
      simp only [Circuit.add, Fin.addCases_left, Fin.addCases_right]
      cases form : Q.gates j with
      | input _ | maximum _ _ => trivial
      | affine _ terms =>
        change (terms.map (fun a => (Fin.natAdd s a.1, a.2))).length ≤ 2
        rw [List.length_map]
        simpa only [form, Gate.IsBinaryMaxAffine] using admissible
      | clamp _ | minimum _ _ | neg _ => simp [form, Gate.IsBinaryMaxAffine] at admissible
  · intro i
    have zero : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Circuit.add, Gate.IsBinaryMaxAffine]

private theorem BinaryMaxAffine.noNot {V : Type} {s : ℕ} {C : Circuit V s}
    (binary : BinaryMaxAffine C) : C.notGates = ∅ := by
  ext i
  simp only [Circuit.mem_notGates, Finset.notMem_empty, iff_false]
  intro isNot
  have admissible := binary i
  cases form : C.gates i <;> simp_all [Gate.isNot, Gate.IsBinaryMaxAffine]

/-- Add a finite family while preserving binary affine fan-in. The evaluation
and description cost of the splice are from ExplicitRealSum. -/
private theorem exists_binary_circuit_sum {V : Type} (n S : ℕ)
    (f : Fin n → (V → ℝ) → ℝ) (domain : (V → ℝ) → Prop)
    (parts : ∀ i, ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧ DescriptionBound C S ∧
      ∀ w, domain w → eval C w C.output = f i w) :
    ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧ DescriptionBound C (n*(S+3)+1) ∧
      ∀ w, domain w → eval C w C.output = ∑ i, f i w := by
  induction n with
  | zero =>
    let C : Circuit V 1 := ⟨fun _ => .affine 0 [], 0⟩
    refine ⟨1, C, ?_, ?_, ?_⟩
    · intro i
      simp [C, Gate.IsBinaryMaxAffine]
    · simp only [Nat.zero_mul, Nat.zero_add]
      constructor
      · rfl
      · simp [Circuit.readCount, C, Gate.readCount]
      · simp [Circuit.parameters, C, Gate.parameters]
      · intro c mem
        have eq : c=0 := by simpa [Circuit.parameters, C, Gate.parameters] using mem
        subst c
        decide
    · intro w _
      rw [eval]
      simp [C]
  | succ n ih =>
    obtain ⟨s, P, binaryP, left, evalLeft⟩ := parts 0
    obtain ⟨t, Q, binaryQ, right, evalRight⟩ :=
      ih (fun i w => f i.succ w) (fun i => parts i.succ)
    refine ⟨s+t+1, P.add Q, binaryP.add binaryQ, ?_, ?_⟩
    · have cost : S+(n*(S+3)+1)+3 = (n+1)*(S+3)+1 := by
        rw [Nat.succ_mul]
        omega
      rw [← cost]
      exact DescriptionBound.add_circuits left right
    · intro w within
      rw [Circuit.eval_add, evalLeft w within, evalRight w within, Fin.sum_univ_succ]

end PEqualNP.ResolutionCover.ExplicitReal

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006)
open PEqualNP.Library (P NP L032)
open PEqualNP.MetaComplexity (L019)
open PEqualNP.Outside.L_meta_61145 (NoShort)
open PEqualNP.ProofComplexity (Satisfiable)
open PEqualNP.Search (KSAT)
open BalancedSlice (BalancedInput ApproximatesBalanced)
open ConnectedGap (BoardConnected)
open ExplicitReal ExplicitReal.BooleanLift ExplicitReal.MaxAffineLift ThresholdCNF
open MonotoneReal (bitValue)
open PerfectCover (Triple perfectCNF)
open Polynomial
open scoped BigOperators

/-- Restrict the balanced optimizer model to binary maxima and nonnegative
affine rows with at most two predecessors. -/
def OneTwoBalancedMaxAffineOptimizers (p : Polynomial ℕ) : Prop :=
  ∀ (B : Finset Triple), BoardConnected B → NoShort (B.card.log2/2) B → Even B.card →
    (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
    ∃ (s : ℕ) (C : Circuit ↥B s) (ε : ℝ), BinaryMaxAffine C ∧
      DescriptionBound C (p.eval B.card) ∧ 1024*ε ≤ B.card ∧
      ApproximatesBalanced B (fun w => eval C w C.output) ε

/-- The Boolean circuit for each weight threshold can be lifted on the
balanced layer, then the threshold indicators sum to the exact optimum. -/
theorem exact_balanced_max_affine_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : Circuit ↥B s), BinaryMaxAffine C ∧ DescriptionBound C (p.eval B.card) ∧
        ApproximatesBalanced B (fun w => eval C w C.output) 0 := by
  classical
  obtain ⟨q, decides⟩ := small
  let R : Polynomial ℕ := (25*X^2+15*X+1)*(12*X+38)
  let S : Polynomial ℕ := 11*X+3+8*q.comp R
  let P := (X+X)*(S+3)+1
  refine ⟨P, ?_⟩
  intro B degree possible
  let n := Fintype.card ↥B
  let total := B.card+B.card/2
  let length := (wordLayout (boardBase B)).length
  obtain ⟨f, membership, gate⟩ := (L019 q.eval (KSAT 3)).mp decides length
  have tCap : total ≤ 2*Fintype.card ↥B := by
    simp only [Fintype.card_coe, total]
    omega
  have separate (k : Pulse n) :
      ∃ (s : ℕ) (D : Circuit ↥B s), BinaryMaxAffine D ∧ DescriptionBound D (S.eval B.card) ∧
        ∀ w, BalancedInput B w → eval D w D.output = thresholdValue B (decodeWeights w) k := by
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
    obtain ⟨s, D, binary, desc, reads⟩ := exists_fixed_sum_boolean_lift taps gate total tCap
    have univLength := boardProjection_length_le B degree k
    rw [wordLen] at univLength
    have lenCap : length ≤ R.eval B.card := by
      simpa [R, wordLengthCap, Polynomial.eval_mul, Polynomial.eval_pow] using univLength
    have qCap := polynomial_eval_mono q lenCap
    have budget : MaxAffineInputRails.budget (Fintype.card ↥B)+8*q.eval length ≤ S.eval B.card := by
      simpa [S, MaxAffineInputRails.budget, Polynomial.eval_mul, Polynomial.eval_comp] using
        Nat.add_le_add_left (Nat.mul_le_mul_left 8 qCap) (11*B.card+3)
    refine ⟨s, D, binary, descriptionBound_le desc budget, ?_⟩
    intro w allowed
    have accepts := membership (tappedBits taps (decodeWeights w))
    rw [encode] at accepts
    have query := accepts.trans (board_ksat_iff_threshold B degree (decodeWeights w) k)
    rw [reads w allowed.1 allowed.2, bitValue, thresholdValue, if_congr query rfl rfl]
  obtain ⟨s, C, binary, desc, reads⟩ := exists_binary_circuit_sum (n+n) (S.eval B.card)
    (fun k w => thresholdValue B (decodeWeights w) k) (BalancedInput B) separate
  have cap : P.eval B.card = (n+n)*(S.eval B.card+3)+1 := by
    simp [P, n, Polynomial.eval_mul]
  refine ⟨s, C, binary, cap.symm ▸ desc, ?_⟩
  let F (w : ↥B → ℝ) := ∑ k : Pulse (Fintype.card ↥B), thresholdValue B (decodeWeights w) k
  have optimum := approximatesOneTwo_zero_of_threshold_sum B possible F (by
    intro x
    have correct : decodeWeights (fun t => if x t then 2 else 1) = x := by
      funext t
      cases hx : x t <;> norm_num [decodeWeights, hx]
    change (∑ k : Pulse (Fintype.card ↥B), thresholdValue B
      (decodeWeights (fun t => if x t then 2 else 1)) k) = _
    rw [correct])
  intro w allowed
  have agreement : eval C w C.output = F w := reads w allowed
  simpa only [agreement] using optimum w allowed.1

theorem np_subset_pPoly_iff_balanced_max_affine_optimizers :
    NP ⊆ PPoly ↔ ∃ p : Polynomial ℕ, OneTwoBalancedMaxAffineOptimizers p := by
  constructor
  · intro small
    obtain ⟨p, exacts⟩ := exact_balanced_max_affine_optimizers_of_ksat3_in_PPoly (small L032.1)
    refine ⟨p, ?_⟩
    intro B _ _ _ degree possible
    obtain ⟨s, C, binary, size, correct⟩ := exacts B degree possible
    exact ⟨s, C, 0, binary, size, by norm_num, correct⟩
  · rintro ⟨p, opt⟩
    apply np_subset_pPoly_iff_balanced_monotone_optimizers.mpr
    refine ⟨p, ?_⟩
    intro B connected long even degree possible
    obtain ⟨s, C, ε, binary, size, radius, correct⟩ := opt B connected long even degree possible
    exact ⟨s, C, ε, size, binary.noNot, radius, fun w range total => correct w ⟨range,total⟩⟩

theorem p_ne_np_of_no_balanced_max_affine_optimizers
    (absent : ∀ p : Polynomial ℕ, ¬ OneTwoBalancedMaxAffineOptimizers p) : P ≠ NP := by
  intro equal
  have small : NP ⊆ PPoly := equal ▸ L006
  obtain ⟨p,opt⟩ := np_subset_pPoly_iff_balanced_max_affine_optimizers.mp small
  exact absent p opt

end PEqualNP.ResolutionCover.RationalSimulation
