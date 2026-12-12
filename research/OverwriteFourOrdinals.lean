import Mathlib

namespace PEqualNP.Research.OverwriteFourOrdinals

/-- The first bit is the control coefficient. The next two bits are the current
activity sign and the feedback evaluated at the active head. -/
def ordinalLetter : Bool → Bool → Bool → Fin 4 → Fin 4
  | false, false, false => ![0, 2, 2, 3]
  | false, false, true  => ![1, 2, 3, 3]
  | false, true,  false => ![0, 0, 1, 2]
  | false, true,  true  => ![0, 1, 1, 3]
  | true,  false, false => ![0, 2, 3, 3]
  | true,  false, true  => ![1, 2, 2, 3]
  | true,  true,  false => ![0, 0, 1, 3]
  | true,  true,  true  => ![0, 1, 1, 2]

theorem ordinalLetter_formula (C e j : Bool) (x : Fin 4) :
    let control := decide (2 ≤ x.val)
    let head := decide (x.val % 2 = 1)
    (ordinalLetter C e j x).val =
      if head = e then 2 * control.toNat + (Bool.xor j (C && control)).toNat
      else 2 * (!e).toNat + control.toNat := by
  cases C <;> cases e <;> cases j <;> fin_cases x <;> decide

theorem ordinalLetter_monotone (C e j : Bool) : Monotone (ordinalLetter C e j) := by
  cases C <;> cases e <;> cases j <;> decide

theorem ordinalLetter_rank_three (C e j : Bool) :
    (Finset.univ.image (ordinalLetter C e j)).card = 3 := by
  cases C <;> cases e <;> cases j <;> decide

theorem adjacent_rank_three (C e f j k : Bool) :
    (Finset.univ.image (ordinalLetter C f k ∘ ordinalLetter C e j)).card = 3 ↔
      if e = f then
        if C then j = false ∧ k = true else j = e ∧ k = e
      else ¬(j = !(!C && e) ∧ k = !(!C && e)) := by
  cases C <;> cases e <;> cases f <;> cases j <;> cases k <;> decide

end PEqualNP.Research.OverwriteFourOrdinals

#print axioms PEqualNP.Research.OverwriteFourOrdinals.ordinalLetter_formula
#print axioms PEqualNP.Research.OverwriteFourOrdinals.ordinalLetter_monotone
#print axioms PEqualNP.Research.OverwriteFourOrdinals.ordinalLetter_rank_three
#print axioms PEqualNP.Research.OverwriteFourOrdinals.adjacent_rank_three
