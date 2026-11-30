import ParityReachInterval
import NearFischerSaturatedOrdinary

namespace PEqualNP.ResolutionCover.SliceComparator

open PEqualNP.Outside.L_lib_823 (Cb)

variable {n a b : ℕ}
variable {L M R : (Fin n → Bool) → Bool}

/-- Keep Hamming parity where the tests at and between the checkpoints pass. -/
def twoCheckpointParity (a b : ℕ) (L M R : (Fin n → Bool) → Bool) (X : Fin n → Bool) : Bool :=
  xor ((decide (hammingWeight X = a) && !L X) ||
    (decide (a < hammingWeight X ∧ hammingWeight X < b) && !M X) ||
    (decide (hammingWeight X = b) && !R X))
    (decide (hammingWeight X % 2 = 0))

private theorem xor_keeps_iff (flip bit : Bool) : xor flip bit = bit ↔ flip = false := by
  cases flip <;> cases bit <;> decide

private theorem check_fails_iff (atLayer accepted : Bool) :
    (atLayer && !accepted) = false ↔ (atLayer = true → accepted = true) := by
  cases atLayer <;> cases accepted <;> decide

theorem onParity_twoCheckpoint_iff (X : Fin n → Bool) :
    OnParity (twoCheckpointParity a b L M R) X ↔
      (hammingWeight X = a → L X = true) ∧ (a < hammingWeight X ∧ hammingWeight X < b → M X = true) ∧
      (hammingWeight X = b → R X = true) := by
  unfold OnParity twoCheckpointParity
  simp only [xor_keeps_iff,Bool.or_eq_false_iff,check_fails_iff,decide_eq_true_eq,and_assoc]

theorem twoCheckpointParity_endpoints (lo : 0 < a) (between : a < b) (hi : b < n)
    (odd : n % 2 = 1) :
    twoCheckpointParity a b L M R (fun _ => false) = true ∧
    twoCheckpointParity a b L M R (fun _ => true) = false := by
  have atBottom := (onParity_twoCheckpoint_iff (a := a) (b := b) (L := L) (M := M) (R := R)
    (fun _ => false)).mpr ⟨by simp [hammingWeight,show 0 ≠ a by omega],by simp [hammingWeight],
      by simp [hammingWeight,show 0 ≠ b by omega]⟩
  have atTop := (onParity_twoCheckpoint_iff (a := a) (b := b) (L := L) (M := M) (R := R)
    (fun _ => true)).mpr ⟨by simp [hammingWeight,show n ≠ a by omega],
      by simp [hammingWeight,not_lt_of_gt hi],by simp [hammingWeight,hi.ne']⟩
  exact ⟨by simpa [OnParity,hammingWeight] using atBottom,by simpa [OnParity,hammingWeight,odd] using atTop⟩

/-- A passing lower word can reach the middle from the bottom. -/
theorem twoCheckpointParity_prefix {A X : Fin n → Bool}
    (ordered : A ≤ X) (atLower : hammingWeight A = a) (belowUpper : hammingWeight X < b)
    (accepted : L A = true) (keeps : ∀ Y, A ≤ Y → Y ≤ X → M Y = true) :
    ParityReach (twoCheckpointParity a b L M R) (fun _ => false) X := by
  have before (Y : Fin n → Bool) (within : Y ≤ X) (lowerPass : hammingWeight Y = a → L Y = true)
      (middlePass : a < hammingWeight Y ∧ hammingWeight Y < b → M Y = true) :
      OnParity (twoCheckpointParity a b L M R) Y :=
    (onParity_twoCheckpoint_iff Y).mpr ⟨lowerPass,middlePass,fun atUpper =>
      (((hammingWeight_mono within).trans_lt belowUpper).ne atUpper).elim⟩
  have first : ParityReach (twoCheckpointParity a b L M R) (fun _ => false) A := by
    apply parityReach_of_interval (fun i => Bool.false_le (A i))
    intro Y _ next
    apply before Y (next.trans ordered)
    · intro same
      rw [eq_of_le_of_hammingWeight_eq next (same.trans atLower.symm)]
      exact accepted
    · intro inside
      have bound := hammingWeight_mono next
      omega
  have second : ParityReach (twoCheckpointParity a b L M R) A X := by
    apply parityReach_of_interval ordered
    intro Y prev next
    apply before Y next
    · intro same
      rw [← eq_of_le_of_hammingWeight_eq prev (atLower.trans same.symm)]
      exact accepted
    · intro _
      exact keeps Y prev next
  exact first.trans second

/-- A passing upper word can reach the top from the middle. -/
theorem twoCheckpointParity_suffix {X B : Fin n → Bool}
    (ordered : X ≤ B) (atUpper : hammingWeight B = b) (aboveLower : a < hammingWeight X)
    (accepted : R B = true) (keeps : ∀ Y, X ≤ Y → Y ≤ B → M Y = true) :
    ParityReach (twoCheckpointParity a b L M R) X (fun _ => true) := by
  have after (Y : Fin n → Bool) (within : X ≤ Y)
      (middlePass : a < hammingWeight Y ∧ hammingWeight Y < b → M Y = true)
      (upperPass : hammingWeight Y = b → R Y = true) : OnParity (twoCheckpointParity a b L M R) Y :=
    (onParity_twoCheckpoint_iff Y).mpr ⟨fun atLower =>
      ((aboveLower.trans_le (hammingWeight_mono within)).ne atLower.symm).elim,middlePass,upperPass⟩
  have first : ParityReach (twoCheckpointParity a b L M R) X B := by
    apply parityReach_of_interval ordered
    intro Y prev next
    apply after Y prev
    · intro _
      exact keeps Y prev next
    · intro same
      rw [eq_of_le_of_hammingWeight_eq next (same.trans atUpper.symm)]
      exact accepted
  have second : ParityReach (twoCheckpointParity a b L M R) B (fun _ => true) := by
    apply parityReach_of_interval (fun i => Bool.le_true (B i))
    intro Y prev _
    apply after Y (ordered.trans prev)
    · intro inside
      have bound := hammingWeight_mono prev
      omega
    · intro same
      rw [← eq_of_le_of_hammingWeight_eq prev (atUpper.trans same.symm)]
      exact accepted
  exact first.trans second

private theorem cb_weight_eq (n k : ℕ) :
    Cb (Fin n) (2*hammingWeightThresholdBudget n+2) (fun X => decide (hammingWeight X = k)) := by
  have built := (cb_hammingWeight_threshold n k).and (cb_hammingWeight_threshold n (k+1)).not
  apply Cb.congr (built.mono (by omega))
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

private theorem cb_weight_even (n : ℕ) :
    Cb (Fin n) (4*n+2) (fun X => decide (hammingWeight X % 2 = 0)) := by
  have parity := Cb.bigXor (s := 0) (ι := Fin n) (I := Fin n)
    (φ := fun i X => X i) (fun i => Cb.var i)
  rw [Fintype.card_fin] at parity
  apply Cb.congr (parity.not.mono (by omega))
  intro X
  change (!(decide (hammingWeight X % 2 = 1))) = decide (hammingWeight X % 2 = 0)
  rcases Nat.mod_two_eq_zero_or_one (hammingWeight X) with even | odd
  · simp [even]
  · simp [odd]

private theorem cb_weight_between (n a b : ℕ) :
    Cb (Fin n) (2*hammingWeightThresholdBudget n+2)
      (fun X => decide (a < hammingWeight X ∧ hammingWeight X < b)) := by
  have built := (cb_hammingWeight_threshold n (a+1)).and (cb_hammingWeight_threshold n b).not
  apply Cb.congr (built.mono (by omega))
  intro X
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

def twoCheckpointGateBudget (n g k h : ℕ) : ℕ :=
  g+k+h+6*hammingWeightThresholdBudget n+4*n+20

theorem cb_twoCheckpointParity {g k h : ℕ}
    (left : Cb (Fin n) g L) (middle : Cb (Fin n) k M) (right : Cb (Fin n) h R) (a b : ℕ) :
    Cb (Fin n) (twoCheckpointGateBudget n g k h) (twoCheckpointParity a b L M R) := by
  have lowerFails := (cb_weight_eq n a).and left.not
  have middleFails := (cb_weight_between n a b).and middle.not
  have upperFails := (cb_weight_eq n b).and right.not
  have built := ((lowerFails.or middleFails).or upperFails).xor (cb_weight_even n)
  apply built.mono
  unfold twoCheckpointGateBudget
  omega

end PEqualNP.ResolutionCover.SliceComparator
