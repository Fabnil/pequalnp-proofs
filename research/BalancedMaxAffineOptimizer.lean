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

private theorem IntegralUnitParameters.add {V : Type} {s t A : ℕ}
    {P : Circuit V s} {Q : Circuit V t} (room : 1≤A)
    (left : IntegralUnitParameters P A) (right : IntegralUnitParameters Q A) :
    IntegralUnitParameters (P.add Q) A := by
  let suitable {j : ℕ} (op : Gate V j) : Prop :=
    (∀ a ∈ op.parameters, a.den=1 ∧ a.num.natAbs≤A) ∧
    ∀ a terms, op=.affine a terms → ∀ term ∈ terms, term.2.val=1
  have good {n : ℕ} (R : Circuit V n) (shape : IntegralUnitParameters R A) (g : Fin n) :
      suitable (R.gates g) :=
    ⟨fun a mem => shape.1 a (R.mem_parameters g mem),shape.2 g⟩
  have gates (g : Fin (s+t+1)) : suitable ((P.add Q).gates g) := by
    refine Fin.addCases (motive := fun u => suitable ((P.add Q).gates u)) ?_ ?_ g
    · intro u
      refine Fin.addCases (motive := fun j => suitable ((P.add Q).gates (j.castAdd 1))) ?_ ?_ u
      · intro j
        simpa only [Circuit.add,Fin.addCases_left,Fin.val_castAdd] using good P left j
      · intro j
        have original := good Q right j
        simp only [Circuit.add,Fin.addCases_left,Fin.addCases_right]
        cases form : Q.gates j with
        | affine bias terms =>
          rw [form] at original
          change suitable (.affine bias (terms.map fun a => (Fin.natAdd s a.1,a.2)))
          refine ⟨?_,?_⟩
          · change ∀ a ∈ bias :: (terms.map (fun z => (Fin.natAdd s z.1,z.2))).map
              (fun z => z.2.val), a.den=1 ∧ a.num.natAbs≤A
            rw [List.map_map]
            exact original.1
          · intro a args gate term mem
            cases gate
            obtain ⟨old,listed,rfl⟩ := List.mem_map.mp mem
            exact original.2 bias terms rfl old listed
        | input _ | clamp _ | minimum _ _ | maximum _ _ | neg _ =>
          constructor
          · change ∀ a ∈ ([] : List ℚ), a.den=1 ∧ a.num.natAbs≤A
            simp
          · intro a terms same
            cases same
    · intro j
      have zero : j = 0 := Subsingleton.elim _ _
      subst j
      simp only [Circuit.add,Fin.addCases_right]
      change suitable (.affine 0 [(P.output.castAdd t,unitWeight),(Fin.natAdd s Q.output,unitWeight)])
      refine ⟨?_,?_⟩
      · intro a mem
        simp [Gate.parameters,unitWeight] at mem
        rcases mem with rfl | rfl <;> norm_num [room]
      · intro a terms gate term mem
        cases gate
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl <;> rfl
  refine ⟨?_,fun g => (gates g).2⟩
  intro a mem
  obtain ⟨_,listed,inside⟩ := List.mem_flatten.mp mem
  obtain ⟨g,rfl⟩ := List.mem_ofFn.mp listed
  exact (gates g).1 a inside

/-- Add a finite family while preserving binary affine fan-in. The evaluation
and description cost of the splice are from ExplicitRealSum. -/
theorem exists_binary_circuit_sum {V : Type} (n S A : ℕ) (room : 1≤A)
    (f : Fin n → (V → ℝ) → ℝ) (domain : (V → ℝ) → Prop)
    (parts : ∀ i, ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧ IntegralUnitParameters C A ∧
      DescriptionBound C S ∧ ∀ w, domain w → eval C w C.output = f i w) :
    ∃ (s : ℕ) (C : Circuit V s), BinaryMaxAffine C ∧ IntegralUnitParameters C A ∧
      DescriptionBound C (n*(S+3)+1) ∧ ∀ w, domain w → eval C w C.output = ∑ i, f i w := by
  induction n with
  | zero =>
    let C : Circuit V 1 := ⟨fun _ => .affine 0 [], 0⟩
    refine ⟨1, C, ?_, ?_, ?_, ?_⟩
    · intro i
      simp [C, Gate.IsBinaryMaxAffine]
    · constructor
      · intro a member
        have equal : a=0 := by simpa [Circuit.parameters,C,Gate.parameters] using member
        subst a
        norm_num
      · intro g a terms gate t member
        cases gate
        simp at member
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
    obtain ⟨s, P, binaryP, integralP, left, evalLeft⟩ := parts 0
    obtain ⟨t, Q, binaryQ, integralQ, right, evalRight⟩ :=
      ih (fun i w => f i.succ w) (fun i => parts i.succ)
    refine ⟨s+t+1, P.add Q, binaryP.add binaryQ, integralP.add room integralQ, ?_, ?_⟩
    · have cost : S+(n*(S+3)+1)+3 = (n+1)*(S+3)+1 := by
        rw [Nat.succ_mul]
        omega
      rw [← cost]
      exact DescriptionBound.add_circuits left right
    · intro w within
      rw [Circuit.eval_add, evalLeft w within, evalRight w within, Fin.sum_univ_succ]

end PEqualNP.ResolutionCover.ExplicitReal

namespace PEqualNP.ResolutionCover.RationalSimulation

open PEqualNP.CircuitLowerBounds (PPoly L006 SIZE)
open PEqualNP.Library (P NP L032)
open PEqualNP.MetaComplexity (HasCircuitSize L019)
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

noncomputable def board_threshold_length_bound : Polynomial ℕ :=
  (25*X^2+15*X+1)*(12*X+38)

/-- Select a Boolean threshold test for the board, and wire its word positions
to constants or raw weight bits. -/
theorem exists_board_boolean_threshold_test (B : Finset Triple)
    (degree : ∀ i j, (degreeFiber B i j).card ≤ 3)
    {q : Polynomial ℕ} (decides : KSAT 3 ∈ SIZE q.eval) (k : Pulse (Fintype.card ↥B)) :
    ∃ (length : ℕ) (taps : Fin length → Bool ⊕ ↥B) (f : (Fin length → Bool) → Bool),
      HasCircuitSize length f (q.eval length) ∧ length ≤ board_threshold_length_bound.eval B.card ∧
      ∀ x : ↥B → Bool, bitValue (f (tappedBits taps x)) = thresholdValue B x k := by
  classical
  let length := (wordLayout (boardBase B)).length
  obtain ⟨f, membership, gate⟩ := (L019 q.eval (KSAT 3)).mp decides length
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
  have univLength := boardProjection_length_le B degree k
  rw [wordLen] at univLength
  have lenCap : length ≤ board_threshold_length_bound.eval B.card := by
    simpa [board_threshold_length_bound, wordLengthCap, Polynomial.eval_mul, Polynomial.eval_pow]
      using univLength
  refine ⟨length,taps,f,gate,lenCap,?_⟩
  intro x
  have accepts := membership (tappedBits taps x)
  rw [encode] at accepts
  have query := accepts.trans (board_ksat_iff_threshold B degree x k)
  rw [bitValue, thresholdValue, if_congr query rfl rfl]

/-- The Boolean circuit for each weight threshold can be lifted on the
balanced layer, then the threshold indicators sum to the exact optimum. -/
theorem exact_balanced_integral_unit_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : Circuit ↥B s), BinaryMaxAffine C ∧
        IntegralUnitParameters C (B.card+B.card/2+2) ∧ DescriptionBound C (p.eval B.card) ∧
        ApproximatesBalanced B (fun w => eval C w C.output) 0 := by
  classical
  obtain ⟨q, decides⟩ := small
  let S : Polynomial ℕ := 11*X+3+8*q.comp board_threshold_length_bound
  let P := (X+X)*(S+3)+1
  refine ⟨P, ?_⟩
  intro B degree possible
  let n := Fintype.card ↥B
  let total := B.card+B.card/2
  have tCap : total ≤ 2*Fintype.card ↥B := by
    simp only [Fintype.card_coe, total]
    omega
  have separate (k : Pulse n) :
      ∃ (s : ℕ) (D : Circuit ↥B s), BinaryMaxAffine D ∧ IntegralUnitParameters D (total+2) ∧
        DescriptionBound D (S.eval B.card) ∧
        ∀ w, BalancedInput B w → eval D w D.output = thresholdValue B (decodeWeights w) k := by
    obtain ⟨length,taps,_,gate,lenCap,threshold⟩ :=
      exists_board_boolean_threshold_test B degree decides k
    obtain ⟨s, D, binary, integral, desc, reads⟩ :=
      exists_fixed_sum_boolean_lift_integral taps gate total tCap
    have qCap := polynomial_eval_mono q lenCap
    have budget : MaxAffineInputRails.budget (Fintype.card ↥B)+8*q.eval length ≤ S.eval B.card := by
      simpa [S, MaxAffineInputRails.budget, Polynomial.eval_mul, Polynomial.eval_comp] using
        Nat.add_le_add_left (Nat.mul_le_mul_left 8 qCap) (11*B.card+3)
    refine ⟨s, D, binary, integral, descriptionBound_le desc budget, ?_⟩
    intro w allowed
    exact (reads w allowed.1 allowed.2).trans (threshold _)
  obtain ⟨s, C, binary, integral, desc, reads⟩ :=
    exists_binary_circuit_sum (n+n) (S.eval B.card) (total+2) (by omega)
    (fun k w => thresholdValue B (decodeWeights w) k) (BalancedInput B) separate
  have cap : P.eval B.card = (n+n)*(S.eval B.card+3)+1 := by
    simp [P, n, Polynomial.eval_mul]
  refine ⟨s, C, binary, integral, cap.symm ▸ desc, ?_⟩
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

theorem exact_balanced_max_affine_optimizers_of_ksat3_in_PPoly (small : KSAT 3 ∈ PPoly) :
    ∃ p : Polynomial ℕ, ∀ (B : Finset Triple),
      (∀ i j, (degreeFiber B i j).card ≤ 3) → Satisfiable (perfectCNF B) →
      ∃ (s : ℕ) (C : Circuit ↥B s), BinaryMaxAffine C ∧ DescriptionBound C (p.eval B.card) ∧
        ApproximatesBalanced B (fun w => eval C w C.output) 0 := by
  obtain ⟨p, optimizers⟩ := exact_balanced_integral_unit_optimizers_of_ksat3_in_PPoly small
  refine ⟨p, fun B degree possible => ?_⟩
  obtain ⟨s,C,binary,_,budget,correct⟩ := optimizers B degree possible
  exact ⟨s,C,binary,budget,correct⟩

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
