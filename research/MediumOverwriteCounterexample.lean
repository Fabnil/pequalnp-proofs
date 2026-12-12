import Mathlib

namespace PEqualNP.Research.MediumOverwriteCounterexample

abbrev State := Fin 128

def bit (value index : Nat) : Bool := value.testBit index

def step (usesControl usesTap color sign : Bool) (tappedIndex : Nat) (x : State) : State :=
  let control := bit x.val 6
  let head := bit x.val 5
  let active := head == sign
  let nextControl := if active then control else !sign
  let shifted := if active then 2 * (x.val % 32) else 62 * control.toNat
  let tap := if active then bit x.val tappedIndex else control
  let feedbackControl := if active then control else !sign
  let emitted := Bool.xor (Bool.xor color (usesTap && tap)) (usesControl && feedbackControl)
  Fin.ofNat 128 (64 * nextControl.toNat + shifted + emitted.toNat)

def doublePacket (color : Bool) (x : State) : State :=
  (List.range 16).foldl (fun x clock =>
    step false true color (Bool.xor (bit clock 2) (bit clock 3)) 1 x) x

def mixedPacket (color : Bool) (x : State) : State :=
  (List.range 32).foldl (fun x clock =>
    let localColor := Bool.xor color (bit clock 1 && !bit clock 0)
    step true true localColor (Bool.xor (bit clock 2) (bit clock 4)) 0 x) x

def singletonPacket (color : Bool) (x : State) : State :=
  (List.range 8).foldl (fun x clock =>
    step true false (Bool.xor color (bit (clock + 6) 2)) (bit clock 2) 0 x) x

def mixedPair (color phase : Bool) (x : State) : State :=
  (List.range 8).foldl (fun x clock =>
    let localColor := Bool.xor color (bit clock 1 && !bit clock 0)
    step true true localColor (Bool.xor phase (bit clock 2)) 0 x) x

def mixedTriple (color phase : Bool) : List State :=
  match color, phase with
  | false, false => [3, 60, 73]
  | false, true => [3, 60, 105]
  | true, false => [22, 67, 124]
  | true, true => [54, 67, 124]

set_option maxRecDepth 16000 in
theorem mixedPair_transfers (color phase source : Bool) :
    (mixedTriple color source).map (mixedPair color phase) = mixedTriple color (!phase) := by
  cases color <;> cases phase <;> cases source <;> decide

set_option maxRecDepth 16000 in
theorem doublePacket_fixedPoints :
    (doublePacket false 0 = 0 ∧ doublePacket false 64 = 64 ∧ doublePacket false 127 = 127) ∧
    (doublePacket true 25 = 25 ∧ doublePacket true 67 = 67 ∧ doublePacket true 76 = 76) := by
  decide

set_option maxRecDepth 16000 in
theorem mixedPacket_fixedPoints :
    (mixedPacket false 3 = 3 ∧ mixedPacket false 60 = 60 ∧ mixedPacket false 73 = 73) ∧
    (mixedPacket true 22 = 22 ∧ mixedPacket true 67 = 67 ∧ mixedPacket true 124 = 124) := by
  decide

set_option maxRecDepth 16000 in
theorem singletonPacket_fixedPoints :
    (singletonPacket false 1 = 1 ∧ singletonPacket false 3 = 3 ∧
      singletonPacket false 51 = 51 ∧ singletonPacket false 124 = 124) ∧
    (singletonPacket true 0 = 0 ∧ singletonPacket true 60 = 60 ∧
      singletonPacket true 67 = 67 ∧ singletonPacket true 99 = 99) := by
  decide

private theorem iterate_fix (f : State → State) (n : Nat) {x : State} (h : f x = x) :
    f^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h]

private theorem three_le_image_iterate (f : State → State) (n : Nat) {a b c : State}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : f a = a) (hb : f b = b) (hc : f c = c) :
    3 ≤ (Finset.univ.image (f^[n])).card := by
  have hcard : ({a, b, c} : Finset State).card = 3 := by simp [hab, hac, hbc]
  rw [← hcard]
  apply Finset.card_le_card
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, iterate_fix f n ha⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, iterate_fix f n hb⟩
  · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, iterate_fix f n hc⟩

theorem doublePacketBothColoursRankAtLeastThree (color : Bool) (n : Nat) :
    3 ≤ (Finset.univ.image ((doublePacket color)^[n])).card := by
  rcases doublePacket_fixedPoints with ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩⟩
  cases color with
  | false => exact three_le_image_iterate _ n (by decide) (by decide) (by decide) ha hb hc
  | true => exact three_le_image_iterate _ n (by decide) (by decide) (by decide) hd he hf

theorem mixedPacketBothColoursRankAtLeastThree (color : Bool) (n : Nat) :
    3 ≤ (Finset.univ.image ((mixedPacket color)^[n])).card := by
  rcases mixedPacket_fixedPoints with ⟨⟨ha, hb, hc⟩, ⟨hd, he, hf⟩⟩
  cases color with
  | false => exact three_le_image_iterate _ n (by decide) (by decide) (by decide) ha hb hc
  | true => exact three_le_image_iterate _ n (by decide) (by decide) (by decide) hd he hf

private theorem fixed_subset_image_iterate (f : State → State) (n : Nat) (states : Finset State)
    (h : ∀ x ∈ states, f x = x) : states.card ≤ (Finset.univ.image (f^[n])).card := by
  apply Finset.card_le_card
  intro x hx
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, iterate_fix f n (h x hx)⟩

theorem singletonPacketBothColoursRankAtLeastFour (color : Bool) (n : Nat) :
    4 ≤ (Finset.univ.image ((singletonPacket color)^[n])).card := by
  rcases singletonPacket_fixedPoints with ⟨⟨ha, hb, hc, hd⟩, ⟨he, hf, hg, hh⟩⟩
  cases color with
  | false =>
    have counts : ({1, 3, 51, 124} : Finset State).card = 4 := by decide
    rw [← counts]
    apply fixed_subset_image_iterate
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  | true =>
    have counts : ({0, 60, 67, 99} : Finset State).card = 4 := by decide
    rw [← counts]
    apply fixed_subset_image_iterate
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

end PEqualNP.Research.MediumOverwriteCounterexample

#print axioms PEqualNP.Research.MediumOverwriteCounterexample.doublePacket_fixedPoints
#print axioms PEqualNP.Research.MediumOverwriteCounterexample.mixedPacket_fixedPoints
#print axioms PEqualNP.Research.MediumOverwriteCounterexample.singletonPacket_fixedPoints
#print axioms PEqualNP.Research.MediumOverwriteCounterexample.mixedPair_transfers
#print axioms PEqualNP.Research.MediumOverwriteCounterexample.doublePacketBothColoursRankAtLeastThree
#print axioms PEqualNP.Research.MediumOverwriteCounterexample.mixedPacketBothColoursRankAtLeastThree
#print axioms PEqualNP.Research.MediumOverwriteCounterexample.singletonPacketBothColoursRankAtLeastFour
