import Mathlib

namespace PEqualNP.Research.ClockOffsetOrder

abbrev Bits (n : ℕ) := Fin n → Bool

/-- Indices increase with numerical significance. -/
def NumericLE {n : ℕ} (left right : Bits n) : Prop :=
  left = right ∨
    ∃ i, left i = false ∧ right i = true ∧ ∀ j, i < j → left j = right j

def applyMask {n : ℕ} (mask state : Bits n) : Bits n :=
  fun j => state j ^^ mask j

private theorem firstSign {n : ℕ} {left right : Bits n} {i : Fin n}
    (ordered : NumericLE left right) (different : left i ≠ right i)
    (above : ∀ j, i < j → left j = right j) :
    left i = false ∧ right i = true := by
  rcases ordered with same | ⟨j, low, high, agreement⟩
  · exact (different (congrFun same i)).elim
  · rcases lt_trichotomy j i with earlier | rfl | later
    · exact (different (agreement i earlier)).elim
    · exact ⟨low, high⟩
    · have same := above j later
      rw [low, high] at same
      contradiction

private theorem xor_false {p q : Bool} (zero : (p ^^ q) = false) : p = q := by
  cases p <;> cases q <;> simp_all

private theorem xor_preserves_difference {p q m : Bool} (different : p ≠ q) :
    (p ^^ m) ≠ (q ^^ m) := by
  cases p <;> cases q <;> cases m <;> simp_all

theorem maskFixedAtFirstDifference {n : ℕ} (left right first second : Bits n)
    (i : Fin n) (different : left i ≠ right i)
    (above : ∀ j, i < j → left j = right j)
    (orderedFirst : NumericLE (applyMask first left) (applyMask first right))
    (orderedSecond : NumericLE (applyMask second left) (applyMask second right)) :
    first i = second i := by
  have sign (mask : Bits n)
      (ordered : NumericLE (applyMask mask left) (applyMask mask right)) :
      left i = mask i := by
    have neq : applyMask mask left i ≠ applyMask mask right i :=
      xor_preserves_difference different
    have agree : ∀ j, i < j → applyMask mask left j = applyMask mask right j := by
      intro j aboveJ
      unfold applyMask
      rw [above j aboveJ]
    exact xor_false (firstSign ordered neq agree).1
  exact (sign first orderedFirst).symm.trans (sign second orderedSecond)

theorem retainedPrefixDeterminesDeleted {n : ℕ} (left right : Bits n)
    (deleted : Fin n → Prop)
    (firstRetained : ∀ k, left k ≠ right k →
      (∀ l, k < l → left l = right l) → ¬deleted k)
    (i : Fin n) (selected : deleted i)
    (aboveRetained : ∀ j, i < j → ¬deleted j → left j = right j) :
    left i = right i := by
  classical
  by_contra difference
  let different : Finset (Fin n) := Finset.univ.filter (fun j => left j ≠ right j)
  have member : i ∈ different := by simp [different, difference]
  have inhabited : different.Nonempty := ⟨i, member⟩
  let k := different.max' inhabited
  have greatest : ∀ j ∈ different, j ≤ k := by
    intro j hj
    exact Finset.le_max' different j hj
  have differs : left k ≠ right k :=
    (Finset.mem_filter.mp (Finset.max'_mem different inhabited)).2
  have agrees : ∀ j, k < j → left j = right j := by
    intro j greater
    by_contra unequal
    exact (not_le_of_gt greater) (greatest j (by simp [different, unequal]))
  have retained := firstRetained k differs agrees
  have strict : i < k := lt_of_le_of_ne (greatest i member) (by
    intro same
    exact retained (same ▸ selected))
  exact differs (aboveRetained k strict retained)

def buffer (seed stream : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => seed i
  | step + 1, 0 => stream step
  | step + 1, i + 1 => buffer seed stream step i

theorem buffer_recent (seed stream : ℕ → Bool) {steps i : ℕ} (recent : i < steps) :
    buffer seed stream steps i = stream (steps - 1 - i) := by
  induction steps generalizing i with
  | zero => omega
  | succ steps ih =>
      cases i with
      | zero => simp [buffer]
      | succ i =>
          change buffer seed stream steps i = stream (steps + 1 - 1 - (i + 1))
          rw [ih (by omega)]
          congr 1
          omega

theorem equalEmissionsFillBuffer (seed stream : ℕ → Bool) {width : ℕ}
    (value : Bool) (equal : ∀ i < width, stream i = value) (i : ℕ) (inside : i < width) :
    buffer seed stream width i = value := by
  rw [buffer_recent seed stream inside]
  exact equal _ (by omega)

theorem emissionReachesHead (seed stream : ℕ → Bool) {width : ℕ}
    (positive : 0 < width) (step : ℕ) :
    buffer seed stream (step + width) (width - 1) = stream step := by
  rw [buffer_recent seed stream (by omega)]
  congr 1
  omega

end PEqualNP.Research.ClockOffsetOrder

#print axioms PEqualNP.Research.ClockOffsetOrder.maskFixedAtFirstDifference
#print axioms PEqualNP.Research.ClockOffsetOrder.retainedPrefixDeterminesDeleted
#print axioms PEqualNP.Research.ClockOffsetOrder.buffer_recent
#print axioms PEqualNP.Research.ClockOffsetOrder.equalEmissionsFillBuffer
#print axioms PEqualNP.Research.ClockOffsetOrder.emissionReachesHead
