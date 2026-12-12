import Mathlib

namespace PEqualNP.Research.ComplementPacket

abbrev Table := Fin 4 → Fin 4

def reverseFour (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | _ => 0

def semantic (a d z : Fin 4) (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => a
  | 1 => 2
  | 2 => d
  | _ => z

def physical (sign : Bool) (f : Table) : Table :=
  if sign then f ∘ reverseFour else reverseFour ∘ f

def signature (f : Table) : List (Fin 4) := [f 0, f 1, f 2, f 3]

def rank (f : Table) : Nat := (Finset.univ.image f).card

def complementChoices : List (Table × Table) :=
  ([(2, 3), (3, 2), (3, 3)] : List (Fin 4 × Fin 4)).flatMap fun (a, a') =>
    ([(0, 0), (1, 0), (1, 1)] : List (Fin 4 × Fin 4)).flatMap fun (d, z) =>
      let good := semantic a d z
      let bad := semantic a' 2 (1 - z)
      [(good, bad), (bad, good)]

def twoRuns (f g : Table × Table) : Table × Table :=
  (physical true g.1 ∘ physical false f.1,
    physical true g.2 ∘ physical false f.2)

def high (p : Table × Table) : Bool := decide (3 ≤ rank p.1 ∧ 3 ≤ rank p.2)

def highPairs : List (Table × Table) :=
  (complementChoices.flatMap fun f => complementChoices.map (twoRuns f)).filter high

def survives (p q : Table × Table) : Bool :=
  high (q.1 ∘ p.1, q.2 ∘ p.2)

def pairSignature (p : Table × Table) : List (Fin 4) × List (Fin 4) :=
  (signature p.1, signature p.2)

set_option maxRecDepth 16000 in
theorem highPairsHaveExactlySixShapes :
    ((highPairs.map pairSignature).eraseDups).length = 6 ∧
      (highPairs.map pairSignature).all (fun p => p ∈ [
        ([0, 1, 1, 2], [1, 2, 2, 3]), ([1, 2, 2, 3], [0, 1, 1, 2]),
        ([0, 1, 1, 2], [1, 2, 3, 3]), ([1, 2, 3, 3], [0, 1, 1, 2]),
        ([0, 1, 2, 2], [1, 2, 2, 3]), ([1, 2, 2, 3], [0, 1, 2, 2])]) = true := by
  decide

set_option maxRecDepth 16000 in
theorem complementaryHighPairsCannotBothSurvive :
    highPairs.all (fun p => highPairs.all (fun q => !survives p q)) = true := by
  decide

theorem atLeastOneComplementPacketHasRankAtMostTwo
    (f g h k : Table × Table)
    (hf : f ∈ complementChoices) (hg : g ∈ complementChoices)
    (hh : h ∈ complementChoices) (hk : k ∈ complementChoices) :
    rank ((twoRuns h k).1 ∘ (twoRuns f g).1) ≤ 2 ∨
      rank ((twoRuns h k).2 ∘ (twoRuns f g).2) ≤ 2 := by
  by_contra! disproved
  have rankComp (a b : Table) : rank (b ∘ a) ≤ rank a ∧ rank (b ∘ a) ≤ rank b := by
    constructor
    · change (Finset.univ.image (b ∘ a)).card ≤ (Finset.univ.image a).card
      rw [← Finset.image_image]
      exact Finset.card_image_le
    · apply Finset.card_le_card
      intro y hy
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨a x, Finset.mem_univ _, rfl⟩
  have hfg : twoRuns f g ∈ highPairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem hg⟩, ?_⟩
    apply decide_eq_true
    have r0 := (rankComp (twoRuns f g).1 (twoRuns h k).1).1
    have r1 := (rankComp (twoRuns f g).2 (twoRuns h k).2).1
    omega
  have hhk : twoRuns h k ∈ highPairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨h, hh, List.mem_map_of_mem hk⟩, ?_⟩
    apply decide_eq_true
    have r0 := (rankComp (twoRuns f g).1 (twoRuns h k).1).2
    have r1 := (rankComp (twoRuns f g).2 (twoRuns h k).2).2
    omega
  have ok := List.all_eq_true.mp complementaryHighPairsCannotBothSurvive _ hfg
  have noSurvivor := List.all_eq_true.mp ok _ hhk
  have survivor : survives (twoRuns f g) (twoRuns h k) = true := by
    apply decide_eq_true
    change 3 ≤ rank ((twoRuns h k).1 ∘ (twoRuns f g).1) ∧
      3 ≤ rank ((twoRuns h k).2 ∘ (twoRuns f g).2)
    omega
  simp [survivor] at noSurvivor

end PEqualNP.Research.ComplementPacket

#print axioms PEqualNP.Research.ComplementPacket.complementaryHighPairsCannotBothSurvive
#print axioms PEqualNP.Research.ComplementPacket.highPairsHaveExactlySixShapes
#print axioms PEqualNP.Research.ComplementPacket.atLeastOneComplementPacketHasRankAtMostTwo
