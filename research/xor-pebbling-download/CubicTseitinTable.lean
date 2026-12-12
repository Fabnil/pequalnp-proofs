import Mathlib

namespace CubicTseitinTable

abbrev Bits := Bool × Bool × Bool

def xor3 (x : Bits) : Bool := Bool.xor (Bool.xor x.1 x.2.1) x.2.2

def sign (s x : Bits) : Bits :=
  (Bool.xor s.1 x.1, Bool.xor s.2.1 x.2.1, Bool.xor s.2.2 x.2.2)

def complement (x : Bits) : Bits := (!x.1, !x.2.1, !x.2.2)

/-- A clause picks one of the two factors of a switch option.
The option is `p ∧ ¬q` when its literal is positive and `¬p ∧ q` when negative. -/
def factor (p q forbidden fromRight : Bool) : Bool :=
  if fromRight then q == forbidden else !(p == forbidden)

def switchClause (p q forbidden choice : Bits) : Bool :=
  factor p.1 q.1 forbidden.1 choice.1 ||
    factor p.2.1 q.2.1 forbidden.2.1 choice.2.1 ||
    factor p.2.2 q.2.2 forbidden.2.2 choice.2.2

def switchVertex (charge : Bool) (p q : Bits) : Prop :=
  ∀ row : Bits, xor3 row ≠ charge → ∀ choice : Bits, switchClause p q row choice = true

private theorem factor_complement (p forbidden choice : Bool) :
    factor p (!p) forbidden choice = !(p == forbidden) := by
  cases p <;> cases forbidden <;> cases choice <;> decide

/-- Every distributed clause rejects exactly its forbidden source row. -/
theorem switchClause_complement (p forbidden choice : Bits) :
    switchClause p (complement p) forbidden choice = true ↔ p ≠ forbidden := by
  simp only [switchClause, complement, factor_complement]
  simp [Prod.ext_iff, or_iff_not_imp_left, and_imp]

/-- After the signed projection the distributed switch CNF is exactly local XOR. -/
theorem switchVertex_complement (charge : Bool) (p : Bits) :
    switchVertex charge p (complement p) ↔ xor3 p = charge := by
  constructor
  · intro h
    by_contra wrong
    have hp := h p wrong (false, false, false)
    exact (switchClause_complement p p (false, false, false)).mp hp rfl
  · intro h row wrong choice
    refine (switchClause_complement p row choice).mpr ?_
    rintro rfl
    exact wrong h

def effectiveCharge (charge : Bool) (s : Bits) : Bool := Bool.xor charge (xor3 s)

theorem xor3_sign (charge : Bool) (s x : Bits) :
    xor3 (sign s x) = charge ↔ xor3 x = effectiveCharge charge s := by
  obtain ⟨s₁, s₂, s₃⟩ := s
  obtain ⟨x₁, x₂, x₃⟩ := x
  cases charge <;> cases s₁ <;> cases s₂ <;> cases s₃ <;>
    cases x₁ <;> cases x₂ <;> cases x₃ <;> decide

def evenRows : Finset Bits :=
  {(false, false, false), (false, true, true), (true, false, true), (true, true, false)}

def oddRows : Finset Bits :=
  {(false, false, true), (false, true, false), (true, false, false), (true, true, true)}

/-- Exact surviving edge assignments for all eight sign patterns and both charges. -/
theorem switchVertex_signed_table (charge : Bool) (s x : Bits) :
    switchVertex charge (sign s x) (complement (sign s x)) ↔
      x ∈ if effectiveCharge charge s then oddRows else evenRows := by
  rw [switchVertex_complement, xor3_sign]
  generalize effectiveCharge charge s = c
  obtain ⟨x₁, x₂, x₃⟩ := x
  cases c <;> cases x₁ <;> cases x₂ <;> cases x₃ <;> decide

theorem survivor_count (charge : Bool) (s : Bits) :
    (Finset.univ.filter (fun x : Bits => xor3 (sign s x) = charge)).card = 4 := by
  have h : (Finset.univ.filter (fun x : Bits => xor3 (sign s x) = charge)) =
      if effectiveCharge charge s then oddRows else evenRows := by
    ext x
    simpa [Finset.mem_filter, switchVertex_complement] using switchVertex_signed_table charge s x
  rw [h]
  cases effectiveCharge charge s <;> decide

end CubicTseitinTable

#print axioms CubicTseitinTable.switchClause_complement
#print axioms CubicTseitinTable.switchVertex_signed_table
#print axioms CubicTseitinTable.survivor_count
