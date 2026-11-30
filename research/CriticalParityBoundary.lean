import CriticalCutCompiler

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n M r g k : ℕ}
variable {f : (Fin n → Bool) → Bool}

def weightBoundaryCut (k : ℕ) (X : Fin n → Bool) : Bool :=
  decide (hammingWeight X ≤ k)

/-- A cut between two consecutive weights is valid if the parity graph
has no edge crossing that boundary. -/
theorem criticalCut_of_excluded_boundary (kLt : k < n)
    (excluded : ∀ ⦃X Y⦄, X ≤ Y → hammingWeight X = k →
      hammingWeight Y = k+1 → OnParity f X → OnParity f Y → False) :
    CriticalCut f (weightBoundaryCut k) := by
  constructor
  · simp [weightBoundaryCut, hammingWeight]
  · simp [weightBoundaryCut, hammingWeight, Nat.not_le_of_lt kLt]
  · intro X Y ordered next px py
    apply Bool.le_iff_imp.mpr
    simp only [weightBoundaryCut, decide_eq_true_eq]
    intro inside
    by_contra! outside
    exact excluded ordered (by omega) (by omega) px py

theorem cb_weightBoundaryCut (n k : ℕ) :
    Cb (Fin n) (hammingWeightThresholdBudget n+1) (weightBoundaryCut k) := by
  apply Cb.congr (cb_hammingWeight_threshold n (k+1)).not
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [weightBoundaryCut, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

/-- Alternation starting at one, with selected vertices reversed on the
two layers bordering the cut. -/
def boundaryParity (u : Fin n) (k : ℕ) (X : Fin n → Bool) : Bool :=
  let even := decide (hammingWeight X % 2 = 0)
  if (hammingWeight X = k ∧ X u = false) ∨ (hammingWeight X = k+1 ∧ X u = true) then
    !even
  else even

theorem boundaryParity_onParity_iff (u : Fin n) (k : ℕ) (X : Fin n → Bool) :
    OnParity (boundaryParity u k) X ↔
      (hammingWeight X = k → X u = true) ∧ (hammingWeight X = k+1 → X u = false) := by
  by_cases first : hammingWeight X = k <;> by_cases second : hammingWeight X = k+1 <;>
    cases bit : X u <;> simp [OnParity, boundaryParity, first, second, bit]

theorem boundaryParity_cut (u : Fin n) (kLt : k < n) :
    CriticalCut (boundaryParity u k) (weightBoundaryCut k) := by
  apply criticalCut_of_excluded_boundary kLt
  intro X Y ordered xWeight yWeight px py
  have xOne := ((boundaryParity_onParity_iff u k X).mp px).1 xWeight
  have yZero := ((boundaryParity_onParity_iff u k Y).mp py).2 yWeight
  have yOne := (Bool.le_iff_imp.mp (ordered u)) xOne
  simp [yZero] at yOne

theorem boundaryParity_endpoints (u : Fin n) (positive : 0 < k) (room : k+1 < n)
    (shape : n+1 = 2*M) :
    boundaryParity u k (fun _ => false) = true ∧
      boundaryParity u k (fun _ => true) = false := by
  have nonzero : 0 ≠ k := by omega
  have notFirst : n ≠ k := by omega
  have notSecond : n ≠ k+1 := by omega
  have odd : n % 2 ≠ 0 := by omega
  constructor
  · simp [boundaryParity, hammingWeight, nonzero]
  · simp [boundaryParity, hammingWeight, notFirst, notSecond, odd]

private theorem weight_indicator (S : Finset (Fin n)) :
    hammingWeight (fun i => decide (i ∈ S)) = S.card := by
  unfold hammingWeight
  congr 1
  ext i
  simp

theorem boundaryParity_layers_nonempty (u : Fin n) (positive : 0 < k) (room : k+1 < n) :
    (∃ X, hammingWeight X = k ∧ OnParity (boundaryParity u k) X) ∧
      (∃ Y, hammingWeight Y = k+1 ∧ OnParity (boundaryParity u k) Y) := by
  let pool := (Finset.univ : Finset (Fin n)).erase u
  have poolCard : pool.card = n-1 := by simp [pool]
  obtain ⟨A, aSub, aCard⟩ := Finset.exists_subset_card_eq (show k-1 ≤ pool.card by omega)
  obtain ⟨B, bSub, bCard⟩ := Finset.exists_subset_card_eq (show k+1 ≤ pool.card by omega)
  let X (i : Fin n) := decide (i ∈ insert u A)
  let Y (i : Fin n) := decide (i ∈ B)
  have noU : u ∉ pool := Finset.notMem_erase _ _
  have weightX : hammingWeight X = k := by
    rw [weight_indicator (insert u A), Finset.card_insert_of_notMem (fun h => noU (aSub h))]
    omega
  have weightY : hammingWeight Y = k+1 := (weight_indicator B).trans bCard
  refine ⟨⟨X, weightX, ?_⟩, ⟨Y, weightY, ?_⟩⟩
  · rw [boundaryParity_onParity_iff, weightX]
    simp [X]
  · rw [boundaryParity_onParity_iff, weightY]
    simp [Y, show u ∉ B from fun hu => noU (bSub hu)]

theorem negation_compiles_boundaryParity (u : Fin n) (positive : 0 < k)
    (room : k+1 < n) (shape : n+1 = 2*M) (limit : M ≤ 2^r)
    (source : Cb (Fin n) g (boundaryParity u k)) :
    NegationComputes
      (saturatedNegationGateBudget n M g
        (criticalCutThresholdBudget n g (hammingWeightThresholdBudget n+1))) r (boundaryParity u k) :=
  negation_compiles_of_criticalCut shape limit (boundaryParity_endpoints u positive room shape).1
    (boundaryParity_cut u (by omega)) source (cb_weightBoundaryCut n k)

private theorem cb_even_weight (n : ℕ) :
    Cb (Fin n) (4*n+2) (fun X => decide (hammingWeight X % 2 = 0)) := by
  have parity := Cb.bigXor (ι := Fin n) (I := Fin n) (s := 0)
    (φ := fun i X => X i) (fun i => Cb.var i)
  rw [Fintype.card_fin] at parity
  apply Cb.congr (parity.not.mono (by omega))
  intro X
  change (!(decide (hammingWeight X % 2 = 1))) = decide (hammingWeight X % 2 = 0)
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight X) with even | odd
  · simp [even]
  · simp [odd]

private theorem cb_exact_weight (n k : ℕ) :
    Cb (Fin n) (2*hammingWeightThresholdBudget n+2) (fun X => decide (hammingWeight X = k)) := by
  have exactWeight := (cb_hammingWeight_threshold n k).and (cb_hammingWeight_threshold n (k+1)).not
  apply Cb.congr (exactWeight.mono (by omega))
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

def boundaryParityCircuitBudget (n : ℕ) : ℕ :=
  4*hammingWeightThresholdBudget n + 4*n + 14

/-- Four weight comparisons and an XOR of the raw bits suffice for the source. -/
theorem cb_boundaryParity (u : Fin n) (k : ℕ) :
    Cb (Fin n) (boundaryParityCircuitBudget n) (boundaryParity u k) := by
  have bit := Cb.var u
  have exception := ((cb_exact_weight n k).and bit.not).or ((cb_exact_weight n (k+1)).and bit)
  have built := exception.xor (cb_even_weight n)
  apply Cb.congr (built.mono (by unfold boundaryParityCircuitBudget; omega))
  intro X
  have flipEq :
      (decide (hammingWeight X = k) && !X u || decide (hammingWeight X = k+1) && X u) =
        decide ((hammingWeight X = k ∧ X u = false) ∨ (hammingWeight X = k+1 ∧ X u = true)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  change xor _ (decide (hammingWeight X % 2 = 0)) = boundaryParity u k X
  rw [flipEq]
  by_cases flipped : (hammingWeight X = k ∧ X u = false) ∨ (hammingWeight X = k+1 ∧ X u = true)
  · simp only [boundaryParity, ite_eq_left flipped, decide_eq_true flipped, Bool.true_xor]
  · simp only [boundaryParity, ite_eq_right flipped, decide_eq_false flipped, Bool.false_xor]

theorem negation_compiles_boundaryParity_explicit (u : Fin n) (positive : 0 < k)
    (room : k+1 < n) (shape : n+1 = 2*M) (limit : M ≤ 2^r) :
    NegationComputes
      (saturatedNegationGateBudget n M (boundaryParityCircuitBudget n)
        (criticalCutThresholdBudget n (boundaryParityCircuitBudget n)
          (hammingWeightThresholdBudget n+1))) r (boundaryParity u k) :=
  negation_compiles_boundaryParity u positive room shape limit (cb_boundaryParity u k)

end PEqualNP.ResolutionCover.SliceComparator
