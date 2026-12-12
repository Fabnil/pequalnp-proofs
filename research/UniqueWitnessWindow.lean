import Mathlib

namespace PEqualNP.Research.UniqueWitnessWindow

/-- Execute the update at its optional distinguished slot. -/
def scan {α : Type*} (event : Option ℕ) (update : α → α) (start : ℕ) :
    ℕ → α → α
  | 0, x => x
  | k + 1, x =>
      if event = some (start + k) then update (scan event update start k x)
      else scan event update start k x

theorem scan_none {α : Type*} (update : α → α) (start len : ℕ) (x : α) :
    scan none update start len x = x := by
  induction len <;> simp [scan, *]

theorem scan_some {α : Type*} (event : ℕ) (update : α → α)
    (start len : ℕ) (x : α) :
    scan (some event) update start len x =
      if start ≤ event ∧ event < start + len then update x else x := by
  induction len with
  | zero => simp [scan]
  | succ len ih =>
    by_cases h : event = start + len
    · have old : ¬ (start ≤ event ∧ event < start + len) := by omega
      have new : start ≤ event ∧ event < start + (len + 1) := by omega
      simp only [scan, Option.some.injEq]
      rw [ite_eq_left h, ih, ite_eq_right old, ite_eq_left new]
    · have same :
          (start ≤ event ∧ event < start + (len + 1)) ↔
            (start ≤ event ∧ event < start + len) := by omega
      simp [scan, ih, h, same]

def up (x : ℕ) : ℕ := min (x + 1) 3

def down (x : ℕ) : ℕ := x - 1

def beforeSlot (event : Option ℕ) (width : ℕ) (phase : Bool) (slot x : ℕ) : ℕ :=
  if phase then scan event down 0 slot (scan event up 0 width x)
  else scan event up 0 slot x

def afterSlot (event : Option ℕ) (width : ℕ) (phase : Bool) (slot x : ℕ) : ℕ :=
  if phase then scan event down slot (width - slot) x
  else scan event down 0 width (scan event up slot (width - slot) x)

def active (event : Option ℕ) (phase : Bool) (slot : ℕ) : Bool :=
  match event with
  | none => false
  | some witness => xor phase (decide (witness < slot))

/-- State (2) is reached from the lower anchor precisely between the two events. -/
theorem beforeSlot_lower (event : Option ℕ) (width : ℕ) (phase : Bool) (slot : ℕ)
    (fits : ∀ j, event = some j → j < width) :
    beforeSlot event width phase slot 1 = if active event phase slot then 2 else 1 := by
  cases event with
  | none => cases phase <;> simp [beforeSlot, scan_none, active]
  | some witness =>
    have hw := fits witness rfl
    cases phase <;> by_cases h : witness < slot <;>
      simp [beforeSlot, scan_some, hw, h, active, up, down]

/-- At inactive slots, state (2) still reaches the upper anchor at block exit. -/
theorem afterSlot_upper (event : Option ℕ) (width : ℕ) (phase : Bool) (slot : ℕ)
    (fits : ∀ j, event = some j → j < width) (hs : slot < width) :
    afterSlot event width phase slot 2 = if active event phase slot then 1 else 2 := by
  cases event with
  | none => cases phase <;> simp [afterSlot, scan_none, active]
  | some witness =>
    have hw := fits witness rfl
    have addSub : slot + (width - slot) = width := by omega
    cases phase <;> by_cases h : witness < slot <;>
      have hs' : slot ≤ witness ↔ ¬ witness < slot := by omega
    all_goals simp [afterSlot, scan_some, hw, h, active, up, down, addSub, hs']

/-- Every coherent labeling has the same state-(2) bit on every slot. The
two assumptions are forward propagation from the lower anchor and backward
propagation from the upper anchor, respectively. -/
theorem active_window_forced (event : Option ℕ) (width : ℕ) (phase : Bool)
    (slot : ℕ) (fits : ∀ j, event = some j → j < width) (hs : slot < width)
    (label : ℕ → Bool)
    (reach : label (beforeSlot event width phase slot 1) = true)
    (forbid : ∀ s, afterSlot event width phase slot s = 2 → label s = false) :
    label 2 = active event phase slot := by
  cases ha : active event phase slot with
  | false =>
    apply forbid
    simp [afterSlot_upper event width phase slot fits hs, ha]
  | true =>
    simpa [beforeSlot_lower event width phase slot fits, ha] using reach

def recover (compare : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, low => low
  | k + 1, low =>
      let mid := low + 2 ^ k
      recover compare k (if compare mid then mid else low)

/-- One comparison per bit recovers a value from its threshold oracle. -/
theorem recover_threshold (compare : ℕ → Bool) (bits low target : ℕ)
    (lo : low ≤ target) (hi : target < low + 2 ^ bits)
    (spec : ∀ q, low ≤ q → q < low + 2 ^ bits →
      (compare q = true ↔ q ≤ target)) :
    recover compare bits low = target := by
  induction bits generalizing low with
  | zero =>
    simp [recover]
    simp at hi
    omega
  | succ bits ih =>
    have pos : 0 < 2 ^ bits := by positivity
    rw [pow_succ] at hi spec
    have atMid : compare (low + 2 ^ bits) = true ↔ low + 2 ^ bits ≤ target :=
      spec _ (by omega) (by omega)
    by_cases yes : compare (low + 2 ^ bits) = true
    · simp only [recover, yes, ite_true]
      apply ih _ (atMid.mp yes) (by omega)
      intro q hqlo hqhi
      exact spec _ (by omega) (by omega)
    · simp only [recover, yes]
      have htarget : target < low + 2 ^ bits := by
        exact lt_of_not_ge (fun hm => yes (atMid.mpr hm))
      apply ih _ lo htarget
      intro q hqlo hqhi
      exact spec _ hqlo (by omega)

/-- Bisection finds a one-to-zero drop with no monotonicity assumption. -/
theorem recover_finds_drop (label : ℕ → Bool) (bits low : ℕ)
    (initial : label low = true) (terminal : label (low + 2 ^ bits) = false) :
    low ≤ recover label bits low ∧ recover label bits low < low + 2 ^ bits ∧
      label (recover label bits low) = true ∧ label (recover label bits low + 1) = false := by
  induction bits generalizing low with
  | zero =>
    simpa [recover] using (show low ≤ low ∧ low < low + 1 ∧
      label low = true ∧ label (low + 1) = false from
      ⟨le_rfl, by omega, initial, by simpa using terminal⟩)
  | succ bits ih =>
    let mid := low + 2 ^ bits
    have split : low + 2 ^ (bits + 1) = mid + 2 ^ bits := by
      dsimp [mid]
      rw [pow_succ]
      omega
    cases hit : label mid with
    | false =>
      have out := ih low initial (show label (low + 2 ^ bits) = false from hit)
      simp only [recover, ← show mid = low + 2 ^ bits from rfl, hit, Bool.false_eq_true, ite_false]
      exact ⟨out.1, by omega, out.2.2⟩
    | true =>
      have out := ih mid hit (by rw [← split]; exact terminal)
      simp only [recover, ← show mid = low + 2 ^ bits from rfl, hit, ite_true]
      exact ⟨by omega, by omega, out.2.2⟩

theorem recover_cap_witness (guard label : ℕ → Bool) (bits : ℕ)
    (initial : label 0 = true) (terminal : label (2 ^ bits) = false)
    (propagate : ∀ i < 2 ^ bits, guard i = false →
      label i = true → label (i + 1) = true) :
    recover label bits 0 < 2 ^ bits ∧ guard (recover label bits 0) = true := by
  have out := recover_finds_drop label bits 0 initial (by simpa using terminal)
  have inside : recover label bits 0 < 2 ^ bits := by simpa using out.2.1
  refine ⟨inside, ?_⟩
  cases hit : guard (recover label bits 0) with
  | true => rfl
  | false =>
    have inconsistent := propagate _ inside hit out.2.2.1
    rw [out.2.2.2] at inconsistent
    contradiction

theorem saturated_cut_forces_hit (guard label : ℕ → Bool) (bits : ℕ)
    (initial : label 0 = true) (terminal : label (2 ^ bits) = false)
    (propagate : ∀ i < 2 ^ bits, guard i = false →
      label i = true → label (i + 1) = true) :
    ∃ i < 2 ^ bits, guard i = true := by
  exact ⟨recover label bits 0, recover_cap_witness guard label bits initial terminal propagate⟩

end PEqualNP.Research.UniqueWitnessWindow

#print axioms PEqualNP.Research.UniqueWitnessWindow.active_window_forced
#print axioms PEqualNP.Research.UniqueWitnessWindow.recover_threshold
#print axioms PEqualNP.Research.UniqueWitnessWindow.recover_finds_drop
#print axioms PEqualNP.Research.UniqueWitnessWindow.recover_cap_witness
#print axioms PEqualNP.Research.UniqueWitnessWindow.saturated_cut_forces_hit
