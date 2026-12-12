import Mathlib

namespace PEqualNP.Research.CoarseFourLetters

def letter (difference : Fin 3) (orMode fresh : Bool) (x : Fin 4) : Fin 4 :=
  let delta := difference.val + 1
  let pivot := if orMode then delta else 3 - delta
  let upper := if orMode then x.val != 0 else x.val == 3
  let singleton := if orMode then x.val == 0 else x.val == 3
  let low := if singleton || x.val == pivot then fresh else decide (pivot < x.val)
  Fin.ofNat 4 (2 * upper.toNat + low.toNat)

def rank (f : Fin 4 → Fin 4) : ℕ :=
  (Finset.univ.image f).card

theorem ordered : ∀ (difference : Fin 3) (mode fresh : Bool),
    Monotone (letter difference mode fresh) := by decide +kernel

theorem rank_left (mode fresh : Bool) :
    rank (letter 0 mode fresh) = (if mode = fresh then 2 else 3) := by
  cases mode <;> cases fresh <;> decide

theorem rank_middle (mode fresh : Bool) :
    rank (letter 1 mode fresh) = 3 := by
  cases mode <;> cases fresh <;> decide

theorem rank_right (mode fresh : Bool) :
    rank (letter 2 mode fresh) = (if mode = fresh then 3 else 2) := by
  cases mode <;> cases fresh <;> decide

theorem middle_pair_stable (oldMode oldFresh mode fresh : Bool) :
    rank (letter 1 mode fresh ∘ letter 1 oldMode oldFresh) = 3 ↔
      (oldMode ≠ oldFresh ∧ mode ≠ fresh) ∨ (mode = fresh ∧ oldMode ≠ mode) := by
  cases oldMode <;> cases oldFresh <;> cases mode <;> cases fresh <;> decide

end PEqualNP.Research.CoarseFourLetters

#print axioms PEqualNP.Research.CoarseFourLetters.ordered
#print axioms PEqualNP.Research.CoarseFourLetters.rank_left
#print axioms PEqualNP.Research.CoarseFourLetters.rank_middle
#print axioms PEqualNP.Research.CoarseFourLetters.rank_right
#print axioms PEqualNP.Research.CoarseFourLetters.middle_pair_stable
