import Mathlib

namespace PEqualNP.Research.CopyPhaseSeparation

def blockWidth (j : ℕ) : ℕ := 1 + 12 * j

theorem normalLimit {j v weight : ℕ} (input : v < blockWidth j)
    (step : weight ≤ 4) : v + weight + 9 ≤ blockWidth (j + 1) := by
  unfold blockWidth at *
  omega

theorem skipLimit {j v weight : ℕ} (underflow : v < weight)
    (step : weight ≤ 4) :
    blockWidth (j + 2) ≤ blockWidth (j + 2) + v - weight + 4 ∧
      blockWidth (j + 2) + v - weight < blockWidth (j + 2) := by
  unfold blockWidth at *
  omega

theorem sourcePhaseUnique {target coord first second : ℕ}
    (firstRoute :
      (target = first + 1 ∧ coord + 9 ≤ blockWidth target) ∨
        (target = first + 2 ∧ blockWidth target ≤ coord + 4))
    (secondRoute :
      (target = second + 1 ∧ coord + 9 ≤ blockWidth target) ∨
        (target = second + 2 ∧ blockWidth target ≤ coord + 4)) :
    first = second := by
  rcases firstRoute with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases secondRoute with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

theorem crossPhaseOrdered {j k d e s t : ℕ} (phaseOrder : j < k)
    (firstStep : j + 1 ≤ d ∧ d ≤ j + 2)
    (secondStep : k + 1 ≤ e ∧ e ≤ k + 2)
    (skip : d = j + 2 → blockWidth d ≤ s + 4)
    (normal : e = k + 1 → t + 9 ≤ blockWidth e) :
    d < e ∨ (d = e ∧ t < s) := by
  by_cases separate : d < e
  · exact Or.inl separate
  · have same : d = e := by omega
    have firstSkip : d = j + 2 := by omega
    have secondNormal : e = k + 1 := by omega
    have lower := skip firstSkip
    have upper := normal secondNormal
    rw [same] at lower
    exact Or.inr ⟨same, by omega⟩

theorem phaseAdvance (phase : ℕ → ℕ) {budget : ℕ}
    (grows : ∀ i < budget, phase i + 1 ≤ phase (i + 1))
    (start length : ℕ) (bounded : start + length ≤ budget) :
    phase start + length ≤ phase (start + length) := by
  induction length with
  | zero => simp
  | succ n ih =>
      have earlier := ih (by omega)
      have next := grows (start + n) (by omega)
      calc
        phase start + (n + 1) = (phase start + n) + 1 := by omega
        _ ≤ phase (start + n) + 1 := Nat.add_le_add_right earlier 1
        _ ≤ phase (start + (n + 1)) := by simpa only [Nat.add_assoc] using next

theorem allUnitStepsOfBudget (phase : ℕ → ℕ) {budget : ℕ}
    (grows : ∀ i < budget, phase i + 1 ≤ phase (i + 1))
    (finish : phase budget ≤ budget) :
    ∀ i ≤ budget, phase i = i := by
  intro i hi
  have lower := phaseAdvance phase grows 0 i (by omega)
  have upper := phaseAdvance phase grows i (budget - i) (by omega)
  have sum : i + (budget - i) = budget := by omega
  rw [sum] at upper
  simp only [Nat.zero_add] at lower
  omega

def clauseCode (a b c : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat

theorem clauseCode_zero (a b c : Bool) :
    clauseCode a b c = 0 ↔ a = false ∧ b = false ∧ c = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem clauseCode_undo (a b c : Bool) :
    4 * c.toNat ≤ clauseCode a b c ∧
      2 * b.toNat ≤ clauseCode a b c - 4 * c.toNat ∧
      a.toNat ≤ clauseCode a b c - 4 * c.toNat - 2 * b.toNat ∧
      clauseCode a b c - 4 * c.toNat - 2 * b.toNat - a.toNat = 0 := by
  unfold clauseCode
  omega

end PEqualNP.Research.CopyPhaseSeparation

#print axioms PEqualNP.Research.CopyPhaseSeparation.normalLimit
#print axioms PEqualNP.Research.CopyPhaseSeparation.skipLimit
#print axioms PEqualNP.Research.CopyPhaseSeparation.sourcePhaseUnique
#print axioms PEqualNP.Research.CopyPhaseSeparation.crossPhaseOrdered
#print axioms PEqualNP.Research.CopyPhaseSeparation.phaseAdvance
#print axioms PEqualNP.Research.CopyPhaseSeparation.allUnitStepsOfBudget
#print axioms PEqualNP.Research.CopyPhaseSeparation.clauseCode_zero
#print axioms PEqualNP.Research.CopyPhaseSeparation.clauseCode_undo
