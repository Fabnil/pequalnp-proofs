import Mathlib

namespace PEqualNP.Research.PeriodicRankFourDoubles

def rawLetter (e j : Bool) (x : Fin 32) : Fin 32 :=
  let c := x.val.testBit 4
  let b := x.val.testBit 3
  if b = e then
    let upperQueue := x.val % 8
    let h := j ^^ c ^^ upperQueue.testBit 1
    Fin.ofNat 32 (16 * c.toNat + 2 * upperQueue + h.toNat)
  else
    let h := j ^^ (!e) ^^ c
    Fin.ofNat 32 (16 * (!e).toNat + 14 * c.toNat + h.toNat)

def period (e j : Bool) : Fin 32 → Fin 32 :=
  rawLetter (!e) j ∘ rawLetter (!e) j ∘ rawLetter e j ∘ rawLetter e j

def plateau (e j : Bool) : Fin 32 → Fin 32 :=
  period e j ∘ period e j

def imagePoint : Bool → Bool → Fin 4 → Fin 32
  | false, false => ![0, 15, 19, 25]
  | false, true  => ![1, 3, 12, 31]
  | true,  false => ![0, 19, 28, 30]
  | true,  true  => ![6, 12, 16, 31]

def bridge : Bool → Bool → Bool → Bool → Fin 4 → Fin 4
  | false, false, false, false => ![0, 1, 2, 3]
  | false, false, false, true  => ![0, 2, 3, 3]
  | false, false, true,  false => ![0, 1, 1, 1]
  | false, false, true,  true  => ![0, 2, 2, 2]
  | false, true,  false, false => ![0, 1, 1, 3]
  | false, true,  false, true  => ![0, 1, 2, 3]
  | false, true,  true,  false => ![0, 0, 0, 3]
  | false, true,  true,  true  => ![0, 0, 1, 3]
  | true,  false, false, false => ![0, 2, 3, 3]
  | true,  false, false, true  => ![0, 3, 3, 3]
  | true,  false, true,  false => ![0, 1, 2, 3]
  | true,  false, true,  true  => ![0, 2, 2, 3]
  | true,  true,  false, false => ![1, 1, 1, 3]
  | true,  true,  false, true  => ![2, 2, 2, 3]
  | true,  true,  true,  false => ![0, 0, 1, 3]
  | true,  true,  true,  true  => ![0, 1, 2, 3]

theorem period_stabilizes (e j : Bool) (x : Fin 32) :
    period e j (plateau e j x) = plateau e j x := by
  cases e <;> cases j <;> revert x <;> decide +kernel

theorem imagePoint_strictMono (e j : Bool) : StrictMono (imagePoint e j) := by
  cases e <;> cases j <;> decide +kernel

theorem plateau_image (e j : Bool) (x : Fin 32) :
    ∃ i : Fin 4, plateau e j x = imagePoint e j i := by
  cases e <;> cases j <;> revert x <;> decide +kernel

theorem ordinal_bridge (e j f k : Bool) (i : Fin 4) :
    plateau f k (imagePoint e j i) = imagePoint f k (bridge e j f k i) := by
  cases e <;> cases j <;> cases f <;> cases k <;> revert i <;> decide +kernel

theorem equal_label (e j : Bool) (i : Fin 4) : bridge e j e j i = i := by
  cases e <;> cases j <;> revert i <;> decide +kernel

def rank (f : Fin 4 → Fin 4) : ℕ := (Finset.univ.image f).card

theorem phase_flip_preserves_three_iff (e j k : Bool) :
    2 < rank (bridge e j (!e) k) ↔ j = k ∧ k = !e := by
  cases e <;> cases j <;> cases k <;> decide +kernel

theorem phase_flip_then_colour_flip_rank (e : Bool) :
    rank (bridge (!e) (!e) (!e) e ∘ bridge e (!e) (!e) (!e)) ≤ 2 := by
  cases e <;> decide +kernel

theorem three_colour_flips (e j : Bool) (i : Fin 4) :
    bridge e j e (!j) (bridge e (!j) e j (bridge e j e (!j) i)) =
      bridge e j e (!j) i := by
  cases e <;> cases j <;> revert i <;> decide +kernel

end PEqualNP.Research.PeriodicRankFourDoubles

#print axioms PEqualNP.Research.PeriodicRankFourDoubles.period_stabilizes
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.imagePoint_strictMono
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.plateau_image
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.ordinal_bridge
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.equal_label
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.phase_flip_preserves_three_iff
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.phase_flip_then_colour_flip_rank
#print axioms PEqualNP.Research.PeriodicRankFourDoubles.three_colour_flips
