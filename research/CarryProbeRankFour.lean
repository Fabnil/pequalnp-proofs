import Mathlib

namespace PEqualNP.Research.CarryProbeRankFour

theorem prefix_sum_sub {A : Type*} [AddCommGroup A] (values : ℕ → A) (n : ℕ) :
    (∑ j ∈ Finset.range n, (values (j + 1) - values j)) = values n - values 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    abel

theorem carryMarker_iff {I A B : Type*} [AddLeftCancelSemigroup A] [AddLeftCancelSemigroup B]
    (code : I → A) (code_injective : Function.Injective code) (assignment : I → B)
    (wanted actual : I) (baseLabel : A) (baseBit target : B) :
    (baseLabel + code actual = baseLabel + code wanted ∧
        baseBit + assignment actual = baseBit + target) ↔
      wanted = actual ∧ assignment actual = target := by
  constructor
  · rintro ⟨label, bit⟩
    exact ⟨(code_injective (add_left_cancel label)).symm, add_left_cancel bit⟩
  · rintro ⟨rfl, bit⟩
    simp [bit]

def scan (ceiling code : ℕ) (selected : Bool) (x : ℕ) : ℕ :=
  if x = 0 then 0
  else if ceiling + 2 ≤ x then ceiling + 2
  else if ceiling + 1 ≤ x ∨ (selected = true ∧ ceiling ≤ x) then ceiling + 1
  else code

theorem scan_monotone {ceiling code : ℕ} (code_le : code ≤ ceiling)
    (selected : Bool) : Monotone (scan ceiling code selected) := by
  intro x y le
  cases selected <;>
    simp only [scan, Bool.false_eq_true, false_and, or_false, eq_self, true_and] <;>
    split_ifs <;> omega

theorem scan_outputs (ceiling code : ℕ) (selected : Bool) (x : ℕ) :
    scan ceiling code selected x ∈ ({0, code, ceiling + 1, ceiling + 2} : Finset ℕ) := by
  simp only [scan]
  split_ifs <;> simp

theorem scan_outputs_without_winner (ceiling code : ℕ) (selected : Bool)
    {x : ℕ} (before_winner : x ≤ ceiling + 1) :
    scan ceiling code selected x ∈ ({0, code, ceiling + 1} : Finset ℕ) := by
  have not_winner : ¬ ceiling + 2 ≤ x := by omega
  simp only [scan, ite_eq_right not_winner]
  split_ifs <;> simp

theorem scan_middle_satisfies_iff {ceiling code x : ℕ} (code_le : code ≤ ceiling)
    (x_pos : 0 < x) (x_middle : x ≤ ceiling) (selected : Bool) :
    scan ceiling code selected x = ceiling + 1 ↔
      selected = true ∧ x = ceiling := by
  have x_nonzero : x ≠ 0 := by omega
  have not_winner : ¬ ceiling + 2 ≤ x := by omega
  have not_sat : ¬ ceiling + 1 ≤ x := by omega
  have code_ne : code ≠ ceiling + 1 := by omega
  rw [scan, ite_eq_right x_nonzero, ite_eq_right not_winner]
  simp only [not_sat, false_or]
  by_cases promotes : selected = true ∧ ceiling ≤ x
  · rw [ite_eq_left promotes]
    exact ⟨fun _ => ⟨promotes.1, by have := promotes.2; omega⟩, fun _ => rfl⟩
  · rw [ite_eq_right promotes]
    exact ⟨fun bad => (code_ne bad).elim, fun ⟨on, maxed⟩ =>
      (promotes ⟨on, by omega⟩).elim⟩

def reflected (ceiling : ℕ) (f : ℕ → ℕ) (x : ℕ) : ℕ :=
  ceiling - f (ceiling - x)

theorem reflected_monotone {ceiling : ℕ} {f : ℕ → ℕ} (ordered : Monotone f) :
    Monotone (reflected ceiling f) := by
  intro x y le
  exact Nat.sub_le_sub_left (ordered (Nat.sub_le_sub_left le ceiling)) ceiling

theorem reflected_probe_safe_and_forced {ceiling : ℕ} (positive : 0 < ceiling)
    {f : ℕ → ℕ} {answer : Bool}
    (outcome : f 0 = if answer then ceiling else 0)
    (winner_fixed : f ceiling = ceiling)
    (left middle right : ℕ → Bool)
    (honors_start : left 0 = true)
    (honors_taboo : right ceiling = false)
    (forward_left : ∀ x, left x ≤ middle (f x))
    (forward_right : ∀ x, middle x ≤ right (reflected ceiling f x)) :
    reflected ceiling f (f 0) ≠ ceiling ∧ middle ceiling = answer := by
  cases answer
  · have out_zero : f 0 = 0 := by simpa using outcome
    have safe : reflected ceiling f (f 0) = 0 := by
      simp [reflected, out_zero, winner_fixed]
    have at_taboo : reflected ceiling f ceiling = ceiling := by
      simp [reflected, out_zero]
    have excluded := forward_right ceiling
    rw [at_taboo, honors_taboo] at excluded
    exact ⟨by omega, le_antisymm excluded (Bool.false_le _)⟩
  · have out_ceiling : f 0 = ceiling := by simpa using outcome
    have safe : reflected ceiling f (f 0) = 0 := by
      simp [reflected, out_ceiling]
    have included := forward_left 0
    rw [honors_start, out_ceiling] at included
    exact ⟨by omega, le_antisymm (Bool.le_true _) included⟩

end PEqualNP.Research.CarryProbeRankFour

#print axioms PEqualNP.Research.CarryProbeRankFour.prefix_sum_sub
#print axioms PEqualNP.Research.CarryProbeRankFour.carryMarker_iff
#print axioms PEqualNP.Research.CarryProbeRankFour.scan_monotone
#print axioms PEqualNP.Research.CarryProbeRankFour.scan_outputs
#print axioms PEqualNP.Research.CarryProbeRankFour.scan_outputs_without_winner
#print axioms PEqualNP.Research.CarryProbeRankFour.scan_middle_satisfies_iff
#print axioms PEqualNP.Research.CarryProbeRankFour.reflected_monotone
#print axioms PEqualNP.Research.CarryProbeRankFour.reflected_probe_safe_and_forced
