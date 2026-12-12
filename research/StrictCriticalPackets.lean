import Mathlib

namespace PEqualNP.Research.StrictCriticalPackets

def shortenedLetter (C l₁ l₂ sign j : Bool) (x : Fin 8) : Fin 8 :=
  let c := x.val.testBit 2
  let b := x.val.testBit 1
  let a := x.val.testBit 0
  if b = sign then
    let feedback := j ^^ (C && c) ^^ (l₁ && b) ^^ (l₂ && a)
    Fin.ofNat 8 (4 * c.toNat + 2 * a.toNat + feedback.toNat)
  else
    Fin.ofNat 8 (4 * (!sign).toNat + 3 * c.toNat)

def alternatingFour (C l₁ l₂ phase : Bool) (word : Fin 16) (x : Fin 8) : Fin 8 :=
  let first := shortenedLetter C l₁ l₂ phase (word.val.testBit 0) x
  let second := shortenedLetter C l₁ l₂ phase (word.val.testBit 1) first
  let third := shortenedLetter C l₁ l₂ (!phase) (word.val.testBit 2) second
  shortenedLetter C l₁ l₂ (!phase) (word.val.testBit 3) third

def alternatingFive (C l₁ l₂ phase : Bool) (word : Fin 32) (x : Fin 8) : Fin 8 :=
  let middle := alternatingFour C l₁ l₂ phase (Fin.ofNat 16 word.val) x
  shortenedLetter C l₁ l₂ phase (word.val.testBit 4) middle

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem alternatingFive_rank_le_three :
    ∀ (C l₁ l₂ phase : Bool) (word : Fin 32),
      (Finset.univ.image (alternatingFive C l₁ l₂ phase word)).card ≤ 3 := by
  decide +kernel

theorem sharp_alternatingFour_fixed :
    ∀ x : Fin 8, (x = 0 ∨ x = 3 ∨ x = 7) →
      alternatingFour false false true false 0 x = x := by
  decide +kernel

def constantFour (C l₁ l₂ phase : Bool) (word : Fin 16) (x : Fin 8) : Fin 8 :=
  let first := shortenedLetter C l₁ l₂ phase (word.val.testBit 0) x
  let second := shortenedLetter C l₁ l₂ phase (word.val.testBit 1) first
  let third := shortenedLetter C l₁ l₂ phase (word.val.testBit 2) second
  shortenedLetter C l₁ l₂ phase (word.val.testBit 3) third

def constantFive (C l₁ l₂ phase : Bool) (word : Fin 32) (x : Fin 8) : Fin 8 :=
  let middle := constantFour C l₁ l₂ phase (Fin.ofNat 16 word.val) x
  shortenedLetter C l₁ l₂ phase (word.val.testBit 4) middle

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem constantFour_rank_le_three :
    ∀ (C l₁ l₂ phase : Bool) (word : Fin 16),
      (Finset.univ.image (constantFour C l₁ l₂ phase word)).card ≤ 3 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem constantFive_one_colour_rank_le_two :
    ∀ (C l₁ l₂ phase : Bool) (word : Fin 32),
      (Finset.univ.image (constantFive C l₁ l₂ phase word)).card ≤ 2 ∨
      (Finset.univ.image (constantFive C l₁ l₂ phase (Fin.ofNat 32 (31 - word.val)))).card ≤ 2 := by
  decide +kernel

end PEqualNP.Research.StrictCriticalPackets

#print axioms PEqualNP.Research.StrictCriticalPackets.alternatingFive_rank_le_three
#print axioms PEqualNP.Research.StrictCriticalPackets.sharp_alternatingFour_fixed
#print axioms PEqualNP.Research.StrictCriticalPackets.constantFour_rank_le_three
#print axioms PEqualNP.Research.StrictCriticalPackets.constantFive_one_colour_rank_le_two
