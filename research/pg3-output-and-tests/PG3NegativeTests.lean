import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup

namespace PnpResearch.PG3NegativeTests

abbrev Label := Fin 13
abbrev Assignment := Fin 26 → Bool

abbrev incident (p l : Label) : Prop := p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9

def avoidingLines (P : Finset Label) : Finset Label :=
  Finset.univ.filter fun l => ∀ p ∈ P, ¬incident p l

def avoidingPoints (L : Finset Label) : Finset Label :=
  Finset.univ.filter fun p => ∀ l ∈ L, ¬incident p l

abbrev pointQuadrangle (P : Finset Label) : Prop :=
  P.card = 4 ∧ ∀ l : Label, (P.filter fun p => incident p l).card ≤ 2

abbrev lineQuadrangle (L : Finset Label) : Prop :=
  L.card = 4 ∧ ∀ p : Label, (L.filter fun l => incident p l).card ≤ 2

def assignment (P L : Finset Label) : Assignment :=
  fun i => Fin.addCases (fun p : Label => decide (p ∈ P)) (fun l : Label => decide (l ∈ L)) i

def seeds : List ℕ :=
  [7405575, 23330829, 5799955, 22282261, 21757977, 21233693, 3735587, 19988517,
    3211303, 19415081, 7372867, 24117317, 7340103, 23085129, 23068749, 22052945,
    5275731, 22020181, 19939425, 19923045, 18890857, 6389891, 6619269, 6357127,
    6570121, 6553741, 6324419, 6308041, 21512457, 21528849, 4751635, 21496089,
    17318185, 20988233, 21004625, 17891877]

def seedAssignment (mask : ℕ) (d : Label) (i : Fin 26) : Bool :=
  decide ((∃ p : Label, mask.testBit (p - d).val = true ∧ i = Fin.castAdd 13 p) ∨
    ∃ l : Label, mask.testBit (13 + (l - d).val) = true ∧ i = Fin.natAdd 13 l)

private abbrev Support := Finset Label × Finset Label

private def fourSets : Finset (Finset Label) := (Finset.univ : Finset Label).powersetCard 4

private def pointQuads : Finset (Finset Label) :=
  fourSets.filter fun P => ∀ l : Label, (P.filter fun p => incident p l).card ≤ 2

private def lineQuads : Finset (Finset Label) :=
  fourSets.filter fun L => ∀ p : Label, (L.filter fun l => incident p l).card ≤ 2

private theorem mem_pointQuads {P : Finset Label} : P ∈ pointQuads ↔ pointQuadrangle P := by
  simp [pointQuads, fourSets]

private theorem mem_lineQuads {L : Finset Label} : L ∈ lineQuads ↔ lineQuadrangle L := by
  simp [lineQuads, fourSets]

private def geometry : Finset Support :=
  pointQuads.image (fun P => (P, avoidingLines P)) ∪ lineQuads.image (fun L => (avoidingPoints L, L))

private def decode (mask : ℕ) (d : Label) : Support :=
  (Finset.univ.filter fun p => mask.testBit (p - d).val,
   Finset.univ.filter fun l => mask.testBit (13 + (l - d).val))

private def seedSupports : List Support :=
  seeds.flatMap fun mask => (List.finRange 13).map (decode mask)

private def shiftedSeeds : Finset Support := seedSupports.toFinset

private theorem mem_seedSupports {s : Support} :
    s ∈ seedSupports ↔ ∃ mask ∈ seeds, ∃ d : Label, s = decode mask d := by
  simp only [seedSupports, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨mask, hm, d, rfl⟩
    exact ⟨mask, hm, d, rfl⟩
  · rintro ⟨mask, hm, d, rfl⟩
    exact ⟨mask, hm, d, rfl⟩

private theorem mem_geometry {s : Support} : s ∈ geometry ↔
    (pointQuadrangle s.1 ∧ s.2 = avoidingLines s.1) ∨
    (lineQuadrangle s.2 ∧ s.1 = avoidingPoints s.2) := by
  rcases s with ⟨P, L⟩
  change (P, L) ∈ geometry ↔
    (pointQuadrangle P ∧ L = avoidingLines P) ∨ (lineQuadrangle L ∧ P = avoidingPoints L)
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨mem_pointQuads.mp hQ, rfl⟩
    · obtain ⟨Q, hQ, he⟩ := Finset.mem_image.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inr ⟨mem_lineQuads.mp hQ, rfl⟩
  · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_pointQuads.mpr h))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_lineQuads.mpr h))

private def translate (A : Finset Label) (d : Label) : Finset Label :=
  A.map ⟨(· + d), fun _ _ h => add_right_cancel h⟩

private theorem mem_translate {A : Finset Label} {d p : Label} :
    p ∈ translate A d ↔ p - d ∈ A := by
  simp only [translate, Finset.mem_map]
  constructor
  · rintro ⟨q, hq, he⟩
    change q + d = p at he
    subst p
    simpa using hq
  · intro hp
    exact ⟨p - d, hp, sub_add_cancel p d⟩

private theorem incident_translate (p l d : Label) :
    incident (p + d) (l + d) ↔ incident p l := by
  simp only [incident, add_right_comm l d, add_right_cancel_iff]

private theorem translate_filter (A : Finset Label) (d : Label) {P Q : Label → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ p, P (p + d) ↔ Q p) :
    (translate A d).filter P = translate (A.filter Q) d := by
  ext p
  simp only [Finset.mem_filter, mem_translate]
  have hp : P p ↔ Q (p - d) := by simpa using h (p - d)
  rw [hp]

private theorem pointQuadrangle_translate {P : Finset Label} (d : Label)
    (h : pointQuadrangle P) : pointQuadrangle (translate P d) := by
  refine ⟨by simpa [translate] using h.1, fun l => ?_⟩
  have hI (p : Label) : incident (p + d) l ↔ incident p (l - d) := by
    simpa using incident_translate p (l - d) d
  rw [translate_filter P d hI]
  simpa [translate] using h.2 (l - d)

private theorem lineQuadrangle_translate {L : Finset Label} (d : Label)
    (h : lineQuadrangle L) : lineQuadrangle (translate L d) := by
  refine ⟨by simpa [translate] using h.1, fun p => ?_⟩
  have hI (l : Label) : incident p (l + d) ↔ incident (p - d) l := by
    simpa using incident_translate (p - d) l d
  rw [translate_filter L d hI]
  simpa [translate] using h.2 (p - d)

private theorem avoids_translate (P : Label → Label → Prop) [∀ p q, Decidable (P p q)]
    (h : ∀ p q d, P (p + d) (q + d) ↔ P p q) (A : Finset Label) (d : Label) :
    (Finset.univ.filter fun l : Label => ∀ p ∈ translate A d, ¬P p l) =
      translate (Finset.univ.filter fun l : Label => ∀ p ∈ A, ¬P p l) d := by
  ext l
  simp only [mem_translate, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hA p hp
    have he : P (p + d) l ↔ P p (l - d) := by simpa using h p (l - d) d
    exact (not_congr he).mp (hA (p + d) (by simpa using hp))
  · intro hA p hp
    have he : P p l ↔ P (p - d) (l - d) := by simpa using h (p - d) (l - d) d
    exact (not_congr he).mpr (hA (p - d) hp)

private theorem decode_translate (mask : ℕ) (d : Label) :
    decode mask d = (translate (decode mask 0).1 d, translate (decode mask 0).2 d) := by
  apply Prod.ext <;> (ext p; simp [decode, mem_translate])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem seed_geometry (mask : ℕ) (hm : mask ∈ seeds) : decode mask 0 ∈ geometry := by
  have good : ∀ mask ∈ seeds,
      (pointQuadrangle (decode mask 0).1 ∧ (decode mask 0).2 = avoidingLines (decode mask 0).1) ∨
      (lineQuadrangle (decode mask 0).2 ∧ (decode mask 0).1 = avoidingPoints (decode mask 0).2) := by
    decide +kernel
  exact mem_geometry.mpr (good mask hm)

private theorem shifted_subset_geometry : shiftedSeeds ⊆ geometry := by
  intro s hs
  obtain ⟨mask, hm, d, rfl⟩ := mem_seedSupports.mp (List.mem_toFinset.mp hs)
  rw [decode_translate]
  rcases mem_geometry.mp (seed_geometry mask hm) with ⟨hQ, hA⟩ | ⟨hQ, hA⟩
  · exact mem_geometry.mpr (Or.inl ⟨pointQuadrangle_translate d hQ,
      by simpa only [hA, avoidingLines] using
        (avoids_translate incident incident_translate (decode mask 0).1 d).symm⟩)
  · exact mem_geometry.mpr (Or.inr ⟨lineQuadrangle_translate d hQ,
      by simpa only [hA, avoidingPoints] using (avoids_translate (fun p l => incident l p)
        (fun p l s => incident_translate l p s) (decode mask 0).2 d).symm⟩)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem pointQuads_card : pointQuads.card = 234 := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem lineQuads_card : lineQuads.card = 234 := by decide +kernel

set_option maxRecDepth 15000 in
private theorem geometry_card_le : geometry.card ≤ 468 := by
  let P := pointQuads.image (fun S => (S, avoidingLines S))
  let L := lineQuads.image (fun S => (avoidingPoints S, S))
  have hP : P.card ≤ pointQuads.card := Finset.card_image_le
  have hL : L.card ≤ lineQuads.card := Finset.card_image_le
  have hn : pointQuads.card + lineQuads.card ≤ 468 := by rw [pointQuads_card, lineQuads_card]
  exact (Finset.card_union_le P L).trans ((Nat.add_le_add hP hL).trans hn)

private def key (s : Support) : ℕ :=
  if s.1.card = 4 then s.1.sum (fun p => 2 ^ p.val)
  else 8192 + s.2.sum (fun l => 2 ^ l.val)

private def checkDistinct : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: rest, seen => !seen.testBit a && checkDistinct rest (seen ||| (2 ^ a))

private theorem checkDistinct_sound {xs : List ℕ} {seen : ℕ}
    (h : checkDistinct xs seen = true) : xs.Nodup ∧ ∀ x ∈ xs, seen.testBit x = false := by
  induction xs generalizing seen with
  | nil => simp
  | cons a rest ih =>
    simp only [checkDistinct, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hp⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, hn⟩, ?_⟩
    · intro ha
      have hz := hp a ha
      simp at hz
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · have hz := hp x hx
        rw [Nat.testBit_or] at hz
        exact (Bool.or_eq_false_iff.mp hz).1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem keys_distinct : checkDistinct (seedSupports.map key) 0 = true := by decide +kernel

private theorem seedSupports_nodup : seedSupports.Nodup := by
  exact List.Nodup.of_map key (checkDistinct_sound keys_distinct).1

set_option maxRecDepth 15000 in
private theorem supports_eq : geometry = shiftedSeeds := by
  symm
  refine Finset.eq_of_subset_of_card_le shifted_subset_geometry ?_
  have hs : shiftedSeeds.card = 468 := by
    rw [shiftedSeeds, List.toFinset_card_of_nodup seedSupports_nodup]
    rfl
  rw [hs]
  exact geometry_card_le

private theorem point_ne_line (p l : Label) : Fin.castAdd 13 p ≠ Fin.natAdd 13 l := by
  intro h
  have v : p.val = 13 + l.val := congrArg Fin.val h
  have := p.isLt
  omega

private theorem decode_assignment (mask : ℕ) (d : Label) :
    assignment (decode mask d).1 (decode mask d).2 = seedAssignment mask d := by
  funext i
  refine Fin.addCases (m := 13) (n := 13) (fun p => ?_) (fun l => ?_) i
  · apply Bool.eq_iff_iff.mpr
    simp only [assignment, decode, seedAssignment, Fin.addCases_left, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact Or.inl ⟨p, h, rfl⟩
    · rintro (⟨p', h, he⟩ | ⟨l, _, h⟩)
      · have e : p = p' := Fin.eq_of_val_eq (congrArg (fun j : Fin 26 => j.val) he)
        simpa only [e] using h
      · exact (point_ne_line p l h).elim
  · apply Bool.eq_iff_iff.mpr
    simp only [assignment, decode, seedAssignment, Fin.addCases_right, decide_eq_true_eq,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      exact Or.inr ⟨l, h, rfl⟩
    · rintro (⟨p, _, h⟩ | ⟨l', h, he⟩)
      · exact (point_ne_line p l h.symm).elim
      · have e : l = l' := Fin.eq_of_val_eq (Nat.add_left_cancel (congrArg Fin.val he))
        simpa only [e] using h

private theorem geometry_iff (reject : Assignment → Prop) :
    (∀ s ∈ geometry, reject (assignment s.1 s.2)) ↔
    (∀ P, pointQuadrangle P → reject (assignment P (avoidingLines P))) ∧
      (∀ L, lineQuadrangle L → reject (assignment (avoidingPoints L) L)) := by
  constructor
  · intro h
    refine ⟨fun P hP => h (P, avoidingLines P) ?_, fun L hL => h (avoidingPoints L, L) ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_pointQuads.mpr hP))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_lineQuads.mpr hL))
  · rintro ⟨hP, hL⟩ s hs
    rcases Finset.mem_union.mp hs with hs | hs
    · obtain ⟨P, hp, rfl⟩ := Finset.mem_image.mp hs
      exact hP P (mem_pointQuads.mp hp)
    · obtain ⟨L, hl, rfl⟩ := Finset.mem_image.mp hs
      exact hL L (mem_lineQuads.mp hl)

/-- The quadrangle inputs in L-meta-4072 and the shifted masks in L-meta-5041 test the same
assignments. Instantiate `reject` with the predicate that a circuit returns false. -/
theorem negative_tests_iff (reject : Assignment → Prop) :
    ((∀ P, pointQuadrangle P → reject (assignment P (avoidingLines P))) ∧
      (∀ L, lineQuadrangle L → reject (assignment (avoidingPoints L) L))) ↔
    ∀ mask ∈ seeds, ∀ d : Label, reject (seedAssignment mask d) := by
  rw [← geometry_iff, supports_eq]
  constructor
  · intro h mask hm d
    rw [← decode_assignment]
    exact h (decode mask d) (List.mem_toFinset.mpr (mem_seedSupports.mpr ⟨mask, hm, d, rfl⟩))
  · intro h s hs
    obtain ⟨mask, hm, d, rfl⟩ := mem_seedSupports.mp (List.mem_toFinset.mp hs)
    rw [decode_assignment]
    exact h mask hm d

end PnpResearch.PG3NegativeTests
