import Mathlib

namespace PEqualNP.Research.MediumSixteenPackets

def letter (cc l₁ l₂ phase feedback : Bool) (x : Fin 16) : Fin 16 :=
  let c := x.val.testBit 3
  let b := x.val.testBit 2
  let a := x.val.testBit 1
  let z := x.val.testBit 0
  let f := !phase
  if b = phase then
    let h := feedback ^^ (cc && c) ^^ (l₁ && a) ^^ (l₂ && z)
    Fin.ofNat 16 (8 * c.toNat + 4 * a.toNat + 2 * z.toNat + h.toNat)
  else
    let h := feedback ^^ (cc && f) ^^ ((l₁ ^^ l₂) && c)
    Fin.ofNat 16 (8 * f.toNat + 6 * c.toNat + h.toNat)

def fourPacket (cc l₁ l₂ phase color : Bool) (feedback : Fin 16) (x : Fin 16) : Fin 16 :=
  let a := letter cc l₁ l₂ phase (feedback.val.testBit 0 ^^ color) x
  let b := letter cc l₁ l₂ phase (feedback.val.testBit 1 ^^ color) a
  let c := letter cc l₁ l₂ (!phase) (feedback.val.testBit 2 ^^ color) b
  letter cc l₁ l₂ (!phase) (feedback.val.testBit 3 ^^ color) c

def rank (f : Fin 16 → Fin 16) : ℕ := (Finset.univ.image f).card

theorem rank_comp_le (f g : Fin 16 → Fin 16) : rank (g ∘ f) ≤ rank f := by
  unfold rank
  rw [← Finset.image_image]
  exact Finset.card_image_le

theorem ordinary_four : ∀ (cc l₁ l₂ phase : Bool) (feedback : Fin 16),
    (cc = true ∨ l₂ = true) →
    rank (fourPacket cc l₁ l₂ phase false feedback) ≤ 3 ∨
      rank (fourPacket cc l₁ l₂ phase true feedback) ≤ 3 := by
  decide +kernel

def ambiguous (l₁ : Bool) : Fin 4 → Fin 16 :=
  if l₁ then ![3,4,11,12] else ![2,5,10,13]

theorem exceptional_cases : ∀ (l₁ phase : Bool) (feedback : Fin 16),
    3 < rank (fourPacket false l₁ false phase false feedback) →
    3 < rank (fourPacket false l₁ false phase true feedback) →
    ∃ j, feedback = ambiguous l₁ j := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem exceptional_eight : ∀ (l₁ phase nextPhase : Bool) (j : Fin 4) (nextFeedback : Fin 16),
    rank (fourPacket false l₁ false nextPhase false nextFeedback ∘
      fourPacket false l₁ false phase false (ambiguous l₁ j)) ≤ 3 ∨
    rank (fourPacket false l₁ false nextPhase true nextFeedback ∘
      fourPacket false l₁ false phase true (ambiguous l₁ j)) ≤ 3 := by
  decide +kernel

theorem forced_rank_three (cc l₁ l₂ phase nextPhase : Bool) (feedback nextFeedback : Fin 16) :
    rank (fourPacket cc l₁ l₂ nextPhase false nextFeedback ∘
      fourPacket cc l₁ l₂ phase false feedback) ≤ 3 ∨
    rank (fourPacket cc l₁ l₂ nextPhase true nextFeedback ∘
      fourPacket cc l₁ l₂ phase true feedback) ≤ 3 := by
  by_cases regular : cc = true ∨ l₂ = true
  · rcases ordinary_four cc l₁ l₂ phase feedback regular with h | h
    · exact Or.inl ((rank_comp_le _ _).trans h)
    · exact Or.inr ((rank_comp_le _ _).trans h)
  · have hcc : cc = false := Bool.eq_false_iff.mpr fun h => regular (Or.inl h)
    have hl₂ : l₂ = false := Bool.eq_false_iff.mpr fun h => regular (Or.inr h)
    subst cc
    subst l₂
    by_cases left : rank (fourPacket false l₁ false phase false feedback) ≤ 3
    · exact Or.inl ((rank_comp_le _ _).trans left)
    by_cases right : rank (fourPacket false l₁ false phase true feedback) ≤ 3
    · exact Or.inr ((rank_comp_le _ _).trans right)
    obtain ⟨j, rfl⟩ := exceptional_cases l₁ phase feedback (by omega) (by omega)
    exact exceptional_eight _ _ _ j _

def constantPacket (cc l₁ l₂ phase color : Bool) (feedback : Fin 16) (x : Fin 16) : Fin 16 :=
  let a := letter cc l₁ l₂ phase (feedback.val.testBit 0 ^^ color) x
  let b := letter cc l₁ l₂ phase (feedback.val.testBit 1 ^^ color) a
  let c := letter cc l₁ l₂ phase (feedback.val.testBit 2 ^^ color) b
  letter cc l₁ l₂ phase (feedback.val.testBit 3 ^^ color) c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem constant_four_forced_rank_three : ∀ (cc l₁ l₂ phase : Bool) (feedback : Fin 16),
    rank (constantPacket cc l₁ l₂ phase false feedback) ≤ 3 ∨
      rank (constantPacket cc l₁ l₂ phase true feedback) ≤ 3 := by
  decide +kernel

end PEqualNP.Research.MediumSixteenPackets

#print axioms PEqualNP.Research.MediumSixteenPackets.forced_rank_three
#print axioms PEqualNP.Research.MediumSixteenPackets.constant_four_forced_rank_three
