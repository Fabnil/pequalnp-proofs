import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

namespace PnpResearch.L54243SmallDP

abbrev Word := BitVec 9
abbrev Support := Finset (Fin 6)

def rawWord (i : Fin 6) : Word :=
  ([7, 56, 448, 73, 146, 292] : List Word).getD i.val 0

private def full : Word := BitVec.allOnes 9

private def initial (S : Support) (t : Word) : Finset Word := {0, full, t} ∪ S.image rawWord

private def close (t : Word) (V : Finset Word) : Finset Word :=
  V ∪ (V.image (fun a => a &&& t) ∪ V.image (fun a => a ||| t))

private theorem close_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a ∈ close t V := Finset.mem_union_left _ ha

private theorem and_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a &&& t ∈ close t V :=
  Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))

private theorem or_intro {t : Word} {V : Finset Word} {a : Word} (ha : a ∈ V) :
    a ||| t ∈ close t V :=
  Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))

private theorem close_mono {t : Word} {U V : Finset Word} (h : U ⊆ V) :
    close t U ⊆ close t V :=
  Finset.union_subset_union h (Finset.union_subset_union
    (Finset.image_mono (fun a => a &&& t) h) (Finset.image_mono (fun a => a ||| t) h))

private theorem or_and_absorb (a t : Word) : (a ||| t) &&& t = t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases h : a.getLsbD i <;> cases k : t.getLsbD i <;> simp [h, k]

private theorem and_or_absorb (a t : Word) : (a &&& t) ||| t = t := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i _
  cases h : a.getLsbD i <;> cases k : t.getLsbD i <;> simp [h, k]

private theorem close_with_and {t a : Word} {V : Finset Word} (ht : t ∈ V)
    (ha : a ∈ close t V) : a &&& t ∈ close t V := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact and_intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [BitVec.and_assoc, BitVec.and_self] using and_intro (t := t) hb
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (or_and_absorb b t).symm ▸ close_intro ht

private theorem close_with_or {t a : Word} {V : Finset Word} (ht : t ∈ V)
    (ha : a ∈ close t V) : a ||| t ∈ close t V := by
  rcases Finset.mem_union.mp ha with ha | ha
  · exact or_intro ha
  rcases Finset.mem_union.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha
    exact (and_or_absorb b t).symm ▸ close_intro ht
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    simpa only [BitVec.or_assoc, BitVec.or_self] using or_intro (t := t) hb

private def halves (S : Support) : Finset Support :=
  S.powerset.filter (fun A => A.Nonempty ∧ (S \ A).Nonempty)

private def products (V W : Finset Word) : Finset Word :=
  V.biUnion (fun a => W.biUnion (fun b => {a &&& b, a ||| b}))

private def joins (S : Support) (f : Support → Finset Word) : Finset Word :=
  (halves S).biUnion (fun A => products (f A) (f (S \ A)))

private def body (t : Word) : Nat → Support → Finset Word
  | 0, S => initial S t
  | n + 1, S => initial S t ∪ joins S (fun A => close t (body t n A))

def table (S : Support) (t : Word) : Finset Word := close t (body t S.card S)

private theorem initial_body {S : Support} {t : Word} (n : Nat) : initial S t ⊆ body t n S := by
  cases n with
  | zero => exact Finset.Subset.refl _
  | succ n => exact Finset.subset_union_left

private theorem initial_mono {A B : Support} {t : Word} (h : A ⊆ B) :
    initial A t ⊆ initial B t :=
  Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_mono rawWord h)

private theorem joins_mono {A B : Support} {f g : Support → Finset Word} (h : A ⊆ B)
    (hfg : ∀ {X Y}, X ⊆ Y → f X ⊆ g Y) : joins A f ⊆ joins B g := by
  intro w hw
  obtain ⟨P, hP, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨hsub, hp, hq⟩ := Finset.mem_filter.mp hP
  obtain ⟨a, ha, hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨b, hb, hw⟩ := Finset.mem_biUnion.mp hw
  have href : P ⊆ P := Finset.Subset.refl _
  have hdiff : A \ P ⊆ B \ P := fun v hv =>
    Finset.mem_sdiff.mpr ⟨h (Finset.mem_sdiff.mp hv).1, (Finset.mem_sdiff.mp hv).2⟩
  refine Finset.mem_biUnion.mpr ⟨P, ?_, Finset.mem_biUnion.mpr
    ⟨a, hfg href ha, Finset.mem_biUnion.mpr ⟨b, hfg hdiff hb, hw⟩⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hsub).trans h),
    hp, hq.mono hdiff⟩

private theorem body_support_mono {t : Word} {A B : Support} (n : Nat) (h : A ⊆ B) :
    body t n A ⊆ body t n B := by
  induction n generalizing A B with
  | zero => exact initial_mono h
  | succ n ih => exact Finset.union_subset_union (initial_mono h) (joins_mono h (fun h' => close_mono (ih h')))

private theorem body_succ_mono (t : Word) (n : Nat) (S : Support) :
    body t n S ⊆ body t (n + 1) S := by
  induction n generalizing S with
  | zero => exact initial_body 1
  | succ n ih =>
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (joins_mono (Finset.Subset.refl _) (fun h => close_mono ((ih _).trans (body_support_mono _ h))))

private theorem body_fuel_mono {t : Word} {S : Support} {a b : Nat} (h : a ≤ b) :
    body t a S ⊆ body t b S := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step h ih => exact ih.trans (body_succ_mono _ _ _)

theorem table_mono {t : Word} {A B : Support} (h : A ⊆ B) : table A t ⊆ table B t :=
  close_mono ((body_support_mono A.card h).trans (body_fuel_mono (Finset.card_le_card h)))

private theorem initial_mem {S : Support} {t a : Word} (h : a ∈ initial S t) : a ∈ table S t :=
  close_intro (initial_body S.card h)

theorem zero_mem (S : Support) (t : Word) : (0 : Word) ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by simp))

theorem one_mem (S : Support) (t : Word) : (511 : Word) ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by
    have h : (511 : Word) = full := by decide +kernel
    simp [h]))

theorem shared_mem (S : Support) (t : Word) : t ∈ table S t :=
  initial_mem (Finset.mem_union_left _ (by simp))

theorem raw_mem {S : Support} {t : Word} {i : Fin 6} (hi : i ∈ S) : rawWord i ∈ table S t :=
  initial_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))

private theorem empty_cases {t a : Word} (ha : a ∈ table ∅ t) : a = 0 ∨ a = full ∨ a = t := by
  have hs : (∅ : Support).card = 0 := rfl
  rw [table, hs] at ha
  simp only [body, initial, Finset.image_empty, Finset.union_empty, close,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at ha
  rcases ha with ha | ⟨b, h, rfl⟩ | ⟨b, h, rfl⟩
  · exact ha
  · rcases h with hz | hf | ht
    · exact Or.inl (by simp [hz])
    · exact Or.inr (Or.inr (by rw [hf]; exact BitVec.allOnes_and))
    · exact Or.inr (Or.inr (by simp [ht]))
  · rcases h with hz | hf | ht
    · exact Or.inr (Or.inr (by simp [hz]))
    · exact Or.inr (Or.inl (by rw [hf]; exact BitVec.allOnes_or))
    · exact Or.inr (Or.inr (by simp [ht]))

private theorem and_empty_left {S : Support} {t a b : Word} (ha : a ∈ table ∅ t)
    (hb : b ∈ table S t) : a &&& b ∈ table S t := by
  rcases empty_cases ha with hz | hf | ht
  · simpa [hz] using zero_mem S t
  · rw [hf, show full &&& b = b from BitVec.allOnes_and]
    exact hb
  · rw [ht, BitVec.and_comm t b]
    exact close_with_and (initial_body S.card (Finset.mem_union_left _ (by simp))) hb

private theorem or_empty_left {S : Support} {t a b : Word} (ha : a ∈ table ∅ t)
    (hb : b ∈ table S t) : a ||| b ∈ table S t := by
  rcases empty_cases ha with hz | hf | ht
  · simpa [hz] using hb
  · rw [hf, show full ||| b = full from BitVec.allOnes_or]
    exact initial_mem (Finset.mem_union_left _ (by simp))
  · rw [ht, BitVec.or_comm t b]
    exact close_with_or (initial_body S.card (Finset.mem_union_left _ (by simp))) hb

private theorem combine_nonempty {A B : Support} {t a b w : Word} (h : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : a ∈ table A t) (hb : b ∈ table B t)
    (hw : w ∈ ({a &&& b, a ||| b} : Finset Word)) : w ∈ table (A ∪ B) t := by
  have hdiff : (A ∪ B) \ A = B := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨ha, hn⟩ => ha.resolve_left hn,
      fun hb => ⟨Or.inr hb, fun ha => Finset.disjoint_left.mp h ha hb⟩⟩
  have hcard : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint h
  have ca := Finset.card_pos.mpr hA
  have cb := Finset.card_pos.mpr hB
  set n := (A ∪ B).card - 1 with hn
  have hns : (A ∪ B).card = n + 1 := by omega
  have ha' : a ∈ close t (body t n A) := close_mono (body_fuel_mono (by omega)) ha
  have hb' : b ∈ close t (body t n B) := close_mono (body_fuel_mono (by omega)) hb
  unfold table
  rw [hns]
  apply close_intro
  apply Finset.mem_union_right
  refine Finset.mem_biUnion.mpr ⟨A, ?_, Finset.mem_biUnion.mpr ⟨a, ha', ?_⟩⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.subset_union_left, hA,
      by simpa only [hdiff] using hB⟩
  · exact Finset.mem_biUnion.mpr ⟨b, by simpa only [hdiff] using hb', hw⟩

theorem and_mem {A B : Support} {t a b : Word} (h : Disjoint A B)
    (ha : a ∈ table A t) (hb : b ∈ table B t) : a &&& b ∈ table (A ∪ B) t := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact combine_nonempty h hA hB ha hb (by simp)
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst B
      simpa [BitVec.and_comm] using and_empty_left hb ha
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using and_empty_left ha hb

theorem or_mem {A B : Support} {t a b : Word} (h : Disjoint A B)
    (ha : a ∈ table A t) (hb : b ∈ table B t) : a ||| b ∈ table (A ∪ B) t := by
  by_cases hA : A.Nonempty
  · by_cases hB : B.Nonempty
    · exact combine_nonempty h hA hB ha hb (by simp)
    · have h0 : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      subst B
      simpa [BitVec.or_comm] using or_empty_left hb ha
  · have h0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    subst A
    simpa using or_empty_left ha hb

def maskSupport (s : Nat) : Support := Finset.univ.filter (fun i : Fin 6 => s.testBit i.val)

def checkedPairs : List (Nat × Nat) :=
  [(0, 0), (0, 511), (1, 7), (2, 56), (4, 448), (8, 73), (10, 121), (16, 146), (17, 151), (18, 186), (32, 292), (36, 484)]

end PnpResearch.L54243SmallDP
