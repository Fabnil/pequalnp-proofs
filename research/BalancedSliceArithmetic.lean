import Mathlib.Algebra.Group.Even
import Lean.Elab.Tactic.Omega

namespace PEqualNP.ResolutionCover.BalancedSlice

/-- On a padded board of size `D`, add exactly `D/2-b` heavy coordinates
to the `b` heavy coordinates already present on the original board. -/
theorem half_padding_count {T D b : ℕ} (room : 2*T≤D) (even : Even D) (heavy : b≤T) :
    D/2-b ≤ D-T ∧ 2*(b+(D/2-b))=D := by
  obtain ⟨d, twice⟩ := even
  omega

/-- Choose the number of new singleton components using only the original
row and component counts. The same padded board supports every input rank. -/
theorem exists_half_padding (T c : ℕ) (positive : 0<T) (components : c≤T) :
    ∃ m : ℕ, let D := T+2*c+1+3*m
      D≤3*T+4 ∧ Even D ∧ 2*T≤D ∧
        ∀ b : ℕ, b≤T → D/2-b ≤ D-T ∧ 2*(b+(D/2-b))=D := by
  let parity := (T+1)%2
  let base := T+2*c+1+3*parity
  let steps := (2*T-base+5)/6
  let m := parity+2*steps
  have parity_le : parity≤1 := by dsimp only [parity]; omega
  have base_le : base≤3*T+4 := by dsimp only [base]; omega
  have base_even : base = 2*((T+1)/2+c+2*parity) := by
    dsimp only [base, parity]
    omega
  have bounds : 2*T≤base+6*steps ∧ base+6*steps≤3*T+4 := by
    by_cases enough : 2*T≤base
    · have no_steps : steps=0 := by
        change (2*T-base+5)/6=0
        rw [Nat.sub_eq_zero_of_le enough]
      simpa only [no_steps, Nat.mul_zero, Nat.add_zero] using And.intro enough base_le
    · have rows := Nat.succ_le_of_lt positive
      dsimp only [steps]
      omega
  have even : Even (base+6*steps) := by
    refine ⟨(T+1)/2+c+2*parity+3*steps, ?_⟩
    omega
  have size_eq : T+2*c+1+3*m = base+6*steps := by
    dsimp only [m, base]
    omega
  refine ⟨m, ?_⟩
  dsimp only
  rw [size_eq]
  exact ⟨bounds.2, even, bounds.1, fun _ heavy => half_padding_count bounds.1 even heavy⟩

end PEqualNP.ResolutionCover.BalancedSlice
