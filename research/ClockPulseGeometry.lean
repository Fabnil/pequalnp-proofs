import RankBarrierDescents
import PerTargetBridge
import Mathlib.Data.Fintype.Fin

namespace PEqualNP.ResolutionCover.SliceComparator.RankBarrier

abbrev ClockPulseWord (n M : ℕ) := Fin ((3*n+1+4*1)+(2*M-5)) → Bool

variable {n M w : ℕ}

def clockPulsePrefix (M w : ℕ) : Fin (2*M-5) → Bool := fun i => decide (i.val < w)

def clockPulsePack (base : Word n 1) (clock : Fin (2*M-5) → Bool) : ClockPulseWord n M :=
  Fin.addCases base clock

def clockPulseBase (X : ClockPulseWord n M) : Word n 1 := fun i => X (i.castAdd (2*M-5))

def clockPulseClock (X : ClockPulseWord n M) : Fin (2*M-5) → Bool :=
  fun i => X (i.natAdd (3*n+1+4*1))

@[simp] theorem clockPulseBase_pack (base : Word n 1) (clock : Fin (2*M-5) → Bool) :
    clockPulseBase (clockPulsePack base clock) = base := by
  funext i
  simp [clockPulseBase,clockPulsePack]

@[simp] theorem clockPulseClock_pack (base : Word n 1) (clock : Fin (2*M-5) → Bool) :
    clockPulseClock (clockPulsePack base clock) = clock := by
  funext i
  simp [clockPulseClock,clockPulsePack]

def clockPulseAt (M w : ℕ) (base : Word n 1) : ClockPulseWord n M :=
  clockPulsePack base (clockPulsePrefix M w)

def clockPulseA (n M w : ℕ) : ClockPulseWord n M := clockPulseAt M w (fun _ => false)

def clockPulseB (n M w : ℕ) : ClockPulseWord n M := clockPulseAt M w (fun _ => true)

def clockPulsePivot (M w : ℕ) (z : Fin n → Bool) : ClockPulseWord n M :=
  clockPulseAt M w (pivot 1 z)

def clockPulsePivotSource (n M w : ℕ) : Fin ((3*n+1+4*1)+(2*M-5)) → Bool ⊕ Fin n :=
  Fin.addCases (pivotSource n 1) (fun i => .inl (clockPulsePrefix M w i))

theorem clockPulsePivot_eq_probe (M w : ℕ) (z : Fin n → Bool) :
    rankProbePivot (clockPulsePivotSource n M w) z = clockPulsePivot M w z := by
  funext i
  refine Fin.addCases (motive := fun j =>
    rankProbePivot (clockPulsePivotSource n M w) z j = clockPulsePivot M w z j) ?_ ?_ i
  · intro j
    simpa only [rankProbePivot,clockPulsePivotSource,Fin.addCases_left,clockPulsePivot,
      clockPulseAt,clockPulsePack] using (pivot_eq_project (q := 1) z j).symm
  · intro j
    simp [rankProbePivot,clockPulsePivotSource,clockPulsePivot,clockPulseAt,clockPulsePack]

theorem clockPulsePrefix_mono (M : ℕ) : Monotone (clockPulsePrefix M) := by
  intro s t ordered i
  exact Bool.le_iff_imp.mpr fun on => decide_eq_true ((of_decide_eq_true on).trans_le ordered)

theorem clockPulsePrefix_weight (within : w ≤ 2*M-5) :
    hammingWeight (clockPulsePrefix M w) = w := by
  simp only [hammingWeight,clockPulsePrefix,decide_eq_true_eq,Fin.card_filter_val_lt,Nat.min_eq_right within]

theorem clockPulseAt_le {X Y : Word n 1} {u v : ℕ} (base : X ≤ Y) (clock : u ≤ v) :
    clockPulseAt M u X ≤ clockPulseAt M v Y := by
  intro i
  refine Fin.addCases (motive := fun j => clockPulseAt M u X j ≤ clockPulseAt M v Y j) ?_ ?_ i
  · intro j
    simpa only [clockPulseAt,clockPulsePack,Fin.addCases_left] using base j
  · intro j
    simpa only [clockPulseAt,clockPulsePack,Fin.addCases_right] using clockPulsePrefix_mono M clock j

theorem clockPulseAt_mono (M : ℕ) (X : Word n 1) : Monotone (fun w => clockPulseAt M w X) :=
  fun _ _ clock => clockPulseAt_le le_rfl clock

theorem clockPulseA_mono (n M : ℕ) : Monotone (clockPulseA n M) :=
  clockPulseAt_mono M (fun _ => false)

theorem clockPulseB_mono (n M : ℕ) : Monotone (clockPulseB n M) :=
  clockPulseAt_mono M (fun _ => true)

theorem clockPulseA_le_at (X : Word n 1) : clockPulseA n M w ≤ clockPulseAt M w X :=
  clockPulseAt_le (fun i => Bool.false_le (X i)) le_rfl

theorem clockPulseAt_le_B (X : Word n 1) : clockPulseAt M w X ≤ clockPulseB n M w :=
  clockPulseAt_le (fun i => Bool.le_true (X i)) le_rfl

theorem clockPulseA_le_pivot (M w : ℕ) (z : Fin n → Bool) :
    clockPulseA n M w ≤ clockPulsePivot M w z := clockPulseA_le_at (pivot 1 z)

theorem clockPulsePivot_le_B (M w : ℕ) (z : Fin n → Bool) :
    clockPulsePivot M w z ≤ clockPulseB n M w := clockPulseAt_le_B (pivot 1 z)

@[simp] theorem clockPulseA_zero (n M : ℕ) : clockPulseA n M 0 = fun _ => false := by
  funext i
  refine Fin.addCases (motive := fun j => clockPulseA n M 0 j = false) ?_ ?_ i
  · intro j
    simp [clockPulseA,clockPulseAt,clockPulsePack]
  · intro j
    simp [clockPulseA,clockPulseAt,clockPulsePack,clockPulsePrefix]

@[simp] theorem clockPulseB_top (n M : ℕ) : clockPulseB n M (2*M-5) = fun _ => true := by
  funext i
  refine Fin.addCases (motive := fun j => clockPulseB n M (2*M-5) j = true) ?_ ?_ i
  · intro j
    simp [clockPulseB,clockPulseAt,clockPulsePack]
  · intro j
    simp [clockPulseB,clockPulseAt,clockPulsePack,clockPulsePrefix,j.isLt]

def clockPulseTarget (h : (Fin n → Bool) → Bool) (X : ClockPulseWord n M) : Bool :=
  xor (decide (hammingWeight (clockPulseClock X) % 2 = 0)) (target h (clockPulseBase X))

theorem clockPulseTarget_at (h : (Fin n → Bool) → Bool) (within : w ≤ 2*M-5) (X : Word n 1) :
    clockPulseTarget h (clockPulseAt M w X) = xor (decide (w % 2 = 0)) (target h X) := by
  simp only [clockPulseTarget,clockPulseAt,clockPulseBase_pack,clockPulseClock_pack,
    clockPulsePrefix_weight within]

theorem clockPulse_base_zero (h : (Fin n → Bool) → Bool) :
    target (q := 1) h (fun _ => false) = false := by
  simp [target,leftControl,rightControl,hammingWeight]

theorem clockPulse_base_top (h : (Fin n → Bool) → Bool) :
    target (q := 1) h (fun _ => true) = false := by
  simp [target,leftControl,rightControl,hammingWeight]

theorem clockPulse_base_pivot (h : (Fin n → Bool) → Bool) (z : Fin n → Bool) :
    target h (pivot 1 z) = false := by simp [target,pivot,hammingWeight]

theorem clockPulseTarget_A (h : (Fin n → Bool) → Bool) (within : w ≤ 2*M-5) :
    clockPulseTarget h (clockPulseA n M w) = decide (w % 2 = 0) := by
  rw [clockPulseA,clockPulseTarget_at h within,clockPulse_base_zero]
  simp

theorem clockPulseTarget_B (h : (Fin n → Bool) → Bool) (within : w ≤ 2*M-5) :
    clockPulseTarget h (clockPulseB n M w) = decide (w % 2 = 0) := by
  rw [clockPulseB,clockPulseTarget_at h within,clockPulse_base_top]
  simp

theorem clockPulseTarget_pivot (h : (Fin n → Bool) → Bool) (within : w ≤ 2*M-5) (z : Fin n → Bool) :
    clockPulseTarget h (clockPulsePivot M w z) = decide (w % 2 = 0) := by
  rw [clockPulsePivot,clockPulseTarget_at h within,clockPulse_base_pivot]
  simp

theorem clockPulseTarget_of_pulse {h : (Fin n → Bool) → Bool} (within : w ≤ 2*M-5)
    {X : Word n 1} (pulse : target h X = true) :
    clockPulseTarget h (clockPulseAt M w X) = decide (w % 2 = 1) := by
  rw [clockPulseTarget_at h within,pulse]
  rcases Nat.mod_two_eq_zero_or_one w with even | odd
  · simp [even]
  · simp [odd]

theorem clockPulse_left_point {h : (Fin n → Bool) → Bool} {z : Fin n → Bool} (yes : h z = true) :
    target h (leftPath 1 z 0) = true ∧ leftPath 1 z 0 ≤ pivot 1 z :=
  ⟨by simpa using target_leftPath (q := 1) yes 0,leftPath_le_pivot z 0⟩

theorem clockPulse_right_point {h : (Fin n → Bool) → Bool} {z : Fin n → Bool} (no : h z = false) :
    target h (rightPath 1 z 0) = true ∧ pivot 1 z ≤ rightPath 1 z 0 :=
  ⟨by simpa using target_rightPath (q := 1) no 0,pivot_le_rightPath z 0⟩

theorem exists_clockPulsePoint (h : (Fin n → Bool) → Bool) : ∃ C : Word n 1, target h C = true := by
  let z : Fin n → Bool := fun _ => false
  cases bit : h z
  · exact ⟨rightPath 1 z 0,(clockPulse_right_point bit).1⟩
  · exact ⟨leftPath 1 z 0,(clockPulse_left_point bit).1⟩

def clockPulsePairCount (w : ℕ) : ℕ := (w+1)/2

theorem clockPulsePairCount_le (large : 3 ≤ M) (within : w ≤ 2*M-5) :
    clockPulsePairCount w ≤ M-2 := by
  unfold clockPulsePairCount
  omega

def clockPulseBeforeLeft (n M w : ℕ) (i : Fin (clockPulsePairCount w)) : ClockPulseWord n M :=
  clockPulseA n M (2*i.val)

def clockPulseBeforeRight (n M w : ℕ) (i : Fin (clockPulsePairCount w)) : ClockPulseWord n M :=
  clockPulseA n M (2*i.val+1)

/-- The pure clock pairs below the left anchor, with their first endpoint
identified for heterogeneous error bounds. -/
theorem clockPulseBefore_data (h : (Fin n → Bool) → Bool) (within : w ≤ 2*M-5) :
    (∀ i : Fin (clockPulsePairCount w),
      (fun _ => false) ≤ clockPulseBeforeLeft n M w i ∧
        clockPulseBeforeLeft n M w i ≤ clockPulseBeforeRight n M w i ∧
        clockPulseBeforeRight n M w i ≤ clockPulseA n M w ∧
        clockPulseTarget h (clockPulseBeforeLeft n M w i) = true ∧
        clockPulseTarget h (clockPulseBeforeRight n M w i) = false) ∧
    (∀ ⦃i j : Fin (clockPulsePairCount w)⦄, i < j →
      clockPulseBeforeRight n M w i ≤ clockPulseBeforeLeft n M w j) ∧
    ∀ i : Fin (clockPulsePairCount w), i.val = 0 → clockPulseBeforeLeft n M w i = fun _ => false := by
  refine ⟨?_,?_,?_⟩
  · intro i
    have room := i.isLt
    unfold clockPulsePairCount at room
    have right : 2*i.val+1 ≤ w := by omega
    have left : 2*i.val ≤ w := by omega
    refine ⟨fun _ => Bool.false_le _,clockPulseA_mono n M (by omega),clockPulseA_mono n M right,?_,?_⟩
    · rw [clockPulseBeforeLeft,clockPulseTarget_A h (left.trans within)]
      exact decide_eq_true (by omega)
    · rw [clockPulseBeforeRight,clockPulseTarget_A h (right.trans within)]
      exact decide_eq_false (by omega)
  · intro i j earlier
    apply clockPulseA_mono n M
    change i.val < j.val at earlier
    omega
  · intro i init
    simp [clockPulseBeforeLeft,init]

theorem clockPulseBefore (h : (Fin n → Bool) → Bool) (within : w ≤ 2*M-5) :
    HasRankDropPairs (clockPulseTarget h) (clockPulsePairCount w) (fun _ => false) (clockPulseA n M w) := by
  have data := clockPulseBefore_data h within
  exact ⟨fun _ => Bool.false_le _,clockPulseBeforeLeft n M w,clockPulseBeforeRight n M w,data.1,data.2.1⟩

/-- The remaining pure clock pairs above the right anchor. -/
theorem clockPulseAfter (h : (Fin n → Bool) → Bool) (large : 3 ≤ M) (within : w ≤ 2*M-5) :
    HasRankDropPairs (clockPulseTarget h) (M-2-clockPulsePairCount w) (clockPulseB n M w) (fun _ => true) := by
  let q := clockPulsePairCount w
  let left (j : Fin (M-2-q)) := clockPulseB n M (2*(q+j.val))
  let right (j : Fin (M-2-q)) := clockPulseB n M (2*(q+j.val)+1)
  have qRoom : q ≤ M-2 := clockPulsePairCount_le large within
  refine ⟨fun _ => Bool.le_true _,left,right,?_,?_⟩
  · intro i
    have room : q+i.val < M-2 := (Nat.add_lt_add_left i.isLt q).trans_eq (Nat.add_sub_of_le qRoom)
    have first : w ≤ 2*(q+i.val) := by dsimp [q,clockPulsePairCount]; omega
    have endRight : 2*(q+i.val)+1 ≤ 2*M-5 := by omega
    have endLeft : 2*(q+i.val) ≤ 2*M-5 := by omega
    refine ⟨clockPulseB_mono n M first,clockPulseB_mono n M (by omega),fun _ => Bool.le_true _,?_,?_⟩
    · dsimp [left]
      rw [clockPulseTarget_B h endLeft]
      exact decide_eq_true (by omega)
    · dsimp [right]
      rw [clockPulseTarget_B h endRight]
      exact decide_eq_false (by omega)
  · intro i j earlier
    apply clockPulseB_mono n M
    change i.val < j.val at earlier
    omega

end PEqualNP.ResolutionCover.SliceComparator.RankBarrier
